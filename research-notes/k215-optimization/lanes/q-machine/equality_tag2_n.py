"""Retag only equality atoms3->2, with total atom-tag swap for proof transport."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import hashlib
import json
import time
import prefix_seed_n as old
import word_dp

HERE=Path(__file__).resolve().parent
n=old.n
q,p,g,w=n.q,n.p,n.g,n.w
axioms=old.axioms
mac=dict(n.mac)
mac['E']=q.pa.mac['Q']
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([mac[t] for t in tokens])


@lru_cache(None)
def swap_formula(f):
    if f==0:return 0
    tag=f%4
    if tag==0:
        a,b=p.unpair(f//4)
        assert a<f and b<f
        return 4*p.pair(swap_formula(a),swap_formula(b))
    return f+1 if tag==2 else f-1 if tag==3 else f


def encode(f,env):
    if isinstance(f,str):return int(f) if f.isdigit() else env[f]
    op,a,b=f
    return p.C(1 if op=='A' else 4,1 if op=='A' else 2 if op=='E' else 0,
               encode(a,env),encode(b,env))


def n1(t):
    return encode(g.guarded,{'a':t}) if isinstance(t,int) else w.I(w.Code('head',('tag2_P',t)),1)


def gate(c,D,H):
    x,y=g.different(c,D),g.different(c,H)
    if x is False or y is False:return 0
    if x is True and y is True:return n1(D)
    return w.Code('gate',(c,D,H))


def word_checks():
    w.M=7
    w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(5,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
    w.gate=gate
    w.POP=[w.AX(0,0,0)]+[w.SHIFT]*9
    w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*7+[w.MP(0)]
    w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*8+[w.MP(0)]
    t,stack,old_d,h,b,D,H,c,z=[w.var(k) for k in ('t','stack','old_d','h','b','D','H','c','z')]
    assert w.run(w.POP,(t,w.cons(z,stack),old_d,h))==(t,stack,0,z)
    assert w.run(w.PUSH,(t,stack,old_d,h))==(0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
    checks=3
    for j in range(1,6):
        word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(7-j)
        assert w.run(word,(t,stack,0,0))==(w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks+=1
    assert w.run(w.DISCARD+[w.AX(0,0,0)]+[w.SHIFT]*8,(t,stack,0,0))==(2,stack,0,0)
    checks+=1
    for x in (0,1,17,w.var('arbitrary_x')):
        word=w.DISCARD+[w.AX(g.successor(x),x,0)]+w.pops(8)
        assert w.run(word,(t,stack,0,0))==(n1(x),stack,0,0)
        checks+=1
    assert n1(0)==116
    for u in (0,1,w.var('u',positive=True)):
        x=w.var('offset')
        word=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*7+w.POP
        assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks+=1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*9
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
    top,stack=2,['old_top']
    regs={'a':'selector','d':'old_d','h':'old_h'}
    ops=['readH','push','copyH','push','copyD','cons','readD',
         'push','copyD','cons','push','copyD','push','copyH','cons',
         'push','copyA','push','copyH','cons','cons','cons']
    def push(v):
        nonlocal top
        stack.append(top)
        top=v
    for op in ops:
        if op=='push':push(0)
        elif op.startswith('copy'):top=p.add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
        elif op=='cons':top=p.C(4,0,stack.pop(),top)
        elif op=='readH':regs['h']=p.add(regs['h'],'y')
        elif op=='readD':regs['d']=p.add(regs['d'],'x')
        else:raise AssertionError(op)
    D,H,c=regs['d'],regs['h'],regs['a']
    rho=p.C(4,0,p.C(4,0,p.C(4,0,H,'old_d'),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    assert top==rho and stack==['old_top',2]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:push(env[token])
        elif token.isdigit():push(int(token))
        else:top=p.C(1 if token=='A' else 4,1 if token=='A' else 2 if token=='E' else 0,stack.pop(),top)
    assert top==encode(g.guarded,env)
    assert stack==['old_top',2,rho]+[encode(f,env) for _,f in axioms[:-1]]
    assert len(stack)-1==7
    return {'uniform_rows':6,'heads_before_saved_top':7,'initial_slot_seed':2,
            'equality_tag':2,'prefix_operations':len(ops),'N2_forward_false':1,
            'N1_zero_antecedent':6,'N1_zero_instance':116,'machine_goal':1,
            'seed_selector':'DISCARD; AX(0,0,0); Shift^8',
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^8',
            'all_unaffected_word_and_CFG_edges_preserved':True}


def main():
    prior=HERE/'prefix-seed-n.sites.json'
    old_hash=hashlib.sha256(prior.read_bytes()).hexdigest()
    assert old_hash=='d314395efe4bad1a6bba13e8de4976f3839522f7c50706c7fafb58d73df7bdc2'
    for f in range(1024):assert swap_formula(swap_formula(f))==f
    for a,b in product(range(24),repeat=2):
        assert swap_formula(4*p.pair(a,b))==4*p.pair(swap_formula(a),swap_formula(b))
    cases=0
    for a,b,c in product(range(4),repeat=3):
        env=dict(zip('abc',(a,b,c)))
        for _,f in axioms:
            assert swap_formula(n.encode(f,env))==encode(f,env)
            cases+=1
    assert [swap_formula(x) for x in (0,1,2,3,7,148)]==[0,1,3,2,6,116]
    p.q.mac=mac
    for a,b in product(range(7),repeat=2):
        v,_=p.macro(['a','b','E'],{'a':a,'b':b,'c':13})
        assert v==4*p.pair(a,b)+2
    assert p.macro(['2'],{'a':5,'b':7,'c':11})[0]==2
    words=word_checks()
    word_dp.e.mac=mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    started=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'equality-tag2-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    assert hashlib.sha256(prior.read_bytes()).hexdigest()==old_hash
    report={'status':'EQUALITY_TAG2_N_SOURCE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(prior.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'contract':contract,
            'involution_cases':1024,'implication_commutation_cases':576,
            'nonlogical_translation_cases':cases,'equality_macro_cases':49,
            'symbolic_command_identities':words,'optimization_seconds':time.monotonic()-started,
            'scope':'Single equality-tag recoding; no literal table yet.'}
    (HERE/'equality-tag2-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
