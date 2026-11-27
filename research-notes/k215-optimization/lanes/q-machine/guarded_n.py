"""Move N's empty-object inequality to the guarded top, with target1.

This changes old P(x)->F to P(x)->1; old x=0 was F->F, not F->1.
The new x=0 instance supplies the old bridge. Prior candidates are read-only.
"""
from pathlib import Path
import hashlib
import json
import time
import adjunction_price as a
import word_dp
import check_q_pa_words as w
import check_q_pa_source as p

HERE=Path(__file__).resolve().parent
q=a.q
guarded=a.I(a.E(a.A('0','a'),'0'),'1')
axioms=a.theories['minimal_predicative'][1:]+a.common+[('N1_direct',guarded)]
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([a.mac[t] for t in tokens])


def encode(f,env):
    if isinstance(f,str):return int(f) if f.isdigit() else env[f]
    op,x,y=f
    return p.C(2 if op=='A' else 4,2 if op=='A' else 3 if op=='E' else 0,
               encode(x,env),encode(y,env))


def successor(x):
    return x+1 if isinstance(x,int) else w.Code('successor',(x,))


def different(x,y):
    if x==y:return False
    if isinstance(x,int) and isinstance(y,int):return x!=y
    if isinstance(x,w.Code) and x.kind=='successor' and (y==0 or y==x.args[0]):return True
    if isinstance(y,w.Code) and y.kind=='successor' and (x==0 or x==y.args[0]):return True
    return None


def n1(x):
    return encode(guarded,{'a':x}) if isinstance(x,int) else w.I(w.Code('head',('P',x)),1)


def gate(c,D,H):
    dc,dh=different(c,D),different(c,H)
    if dc is False or dh is False:return 0
    if dc is True and dh is True:return n1(D)
    return w.Code('gate',(c,D,H))


def word_checks():
    w.M=9
    w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(7,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
    w.gate=gate
    w.POP=[w.AX(0,0,0)]+[w.SHIFT]*(w.M+2)
    w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*w.M+[w.MP(0)]
    w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*(w.M+1)+[w.MP(0)]
    t,stack,d,h,b,D,H,c,z=[w.var(n) for n in ('t','stack','d','h','b','D','H','c','z')]
    assert w.run(w.POP,(t,w.cons(z,stack),d,h))==(t,stack,0,z)
    assert w.run(w.PUSH,(t,stack,d,h))==(0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
    checks=3
    for j in range(1,8):
        word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(w.M-j)
        assert w.run(word,(t,stack,0,0))==(w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks+=1
    for x in (0,1,17,w.var('arbitrary_x')):
        word=w.DISCARD+[w.AX(successor(x),x,0)]+w.pops(w.M+1)
        assert w.run(word,(t,stack,0,0))==(n1(x),stack,0,0)
        checks+=1
    assert n1(0)==548
    for u in (0,w.var('u',positive=True)):
        x=w.var('offset')
        word=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*w.M+w.POP
        assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks+=1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(w.M+2)
        assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),stack)),0,0))==(None if ant==1 else (b,stack,0,0))
        checks+=1
    return checks


def composition(source):
    rows=json.loads(source.read_text())
    explicit=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    explicit=q.sp.apply_closed_splices(explicit,{(50,131):q.mac['2']})
    assert [r[1:] for r in rows]==[r[1:] for r in q.s.sites(explicit)]
    assert q.s.graph_intervals(rows)==q.s.graph_intervals(q.s.sites(explicit))
    assert q.s.graph_intervals(rows)==q.s.graph_arithmetic(rows)[0]
    # The retained prefix has the already checked effect on d/h and rho8.
    D,H,c=p.add('old_d','x'),p.add('old_h','y'),'selector'
    rho=p.C(4,0,p.C(4,0,p.C(4,0,H,'old_d'),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    top,stack=rho,['old_top',2]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:stack.append(top);top=env[token]
        elif token.isdigit():stack.append(top);top=int(token)
        else:top=p.C(2 if token=='A' else 4,2 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    expected=[encode(f,env) for _,f in axioms]
    assert top==encode(guarded,env)
    assert stack==['old_top',2,rho]+expected[:-1]
    assert len(stack)-1==9
    return {'uniform_rows':len(expected),'heads_before_saved_top':9,
            'parameter_roles':{'a':'old_d+x','b':'old_h+y','c':'AX selector'},
            'guard':'c differs from D and H','complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^10',
            'top':'E(A(0,D),0)->1','all_unaffected_word_and_CFG_edges_preserved':True}


def main():
    previous=HERE/'adjunction-minimal_predicative.sites.json'
    assert hashlib.sha256(previous.read_bytes()).hexdigest()=='2c27550131cee66ee9066e129a48065d9f9241ec550f136caa947130480d8b53'
    word_dp.e.mac=a.mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    start=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'guarded-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    identities=word_checks()
    # Four propositional truth values suffice to independently check the
    # displayed fixed-size forward/backward refutation adapter schemata.
    truth_cases=0
    for P in (False,True):
        for F in (False,True):
            for Z in (False,True):
                imp=lambda x,y:not x or y
                assert imp(imp(P,F) and imp(F,Z),imp(P,Z))
                assert imp(imp(Z,F) and imp(P,Z),imp(P,F))
                assert imp(imp(imp(Z,F),Z),Z) # Peirce closing the deduction
                truth_cases+=1
    report={'status':'GUARDED_N_SOURCE_AND_SELECTOR_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(previous.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'output_families':8,
            'contract':contract,'symbolic_word_identities':identities,
            'refutation_adapter_truth_cases':truth_cases,
            'optimization_seconds':time.monotonic()-start,
            'scope':'Exact source and bounded/symbolic checks; no new literal table yet.'}
    (HERE/'guarded-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
