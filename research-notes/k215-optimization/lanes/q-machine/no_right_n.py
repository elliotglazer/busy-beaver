"""Delete only RIGHT congruence from Q210; keep all prior sources immutable."""
from pathlib import Path
from itertools import product
import hashlib
import json
import time
import dense_seed_n as d
import word_dp

HERE=Path(__file__).resolve().parent
q,p,g,w=d.q,d.p,d.g,d.w
mac=d.mac
axioms=[(name,f) for name,f in d.axioms if name!='congruence_right']
assert len(axioms)==7 and len(d.axioms)==8
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([mac[t] for t in tokens])
encode,n1,gate=d.encode,d.n1,d.gate


def word_checks():
    w.M=8
    w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(6,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
    w.gate=gate
    w.POP=[w.AX(0,0,0)]+[w.SHIFT]*10
    w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*8+[w.MP(0)]
    w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*9+[w.MP(0)]
    t,stack,old_d,h,b,D,H,c,z=[w.var(n) for n in ('t','stack','old_d','h','b','D','H','c','z')]
    assert w.run(w.POP,(t,w.cons(z,stack),old_d,h))==(t,stack,0,z)
    assert w.run(w.PUSH,(t,stack,old_d,h))==(0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
    checks=3
    for j in range(1,7):
        word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(8-j)
        assert w.run(word,(t,stack,0,0))==(w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks+=1
    for x in (0,1,17,w.var('arbitrary_x')):
        word=w.DISCARD+[w.AX(g.successor(x),x,0)]+w.pops(9)
        assert w.run(word,(t,stack,0,0))==(n1(x),stack,0,0)
        checks+=1
    assert n1(0)==148
    for u in (0,w.var('u',positive=True)):
        x=w.var('offset')
        word=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*8+w.POP
        assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks+=1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*10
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
    D,H,c=p.add('old_d','x'),p.add('old_h','y'),'selector'
    rho=p.C(4,0,p.C(4,0,p.C(4,0,H,'old_d'),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    top,stack=rho,['old_top',2]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:stack.append(top);top=env[token]
        elif token.isdigit():stack.append(top);top=int(token)
        else:top=p.C(1 if token=='A' else 4,1 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    assert top==encode(g.guarded,env)
    assert stack==['old_top',2,rho]+[encode(f,env) for _,f in axioms[:-1]]
    assert len(stack)-1==8
    return {'uniform_rows':7,'heads_before_saved_top':8,'reflexivity_output':3,
            'relative_false':7,'bridge_instance':148,'machine_goal':1,
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^9',
            'all_unaffected_word_and_CFG_edges_preserved':True}


def finite_obstruction():
    color=lambda x:x.bit_count()%2
    eq=lambda x,y:color(x)==color(y)
    app=lambda x,y:x|(1<<color(y))
    counts={'seed':1,'N1':0,'N2':0,'common_origin':0,'RIGHT':0}
    assert eq(0,0)
    for x in range(4):
        assert not eq(app(0,x),0)
        counts['N1']+=1
    for x,y,z in product(range(4),repeat=3):
        assert eq(app(app(x,y),z),app(x,y))==(eq(app(x,z),x) or eq(z,y))
        counts['N2']+=1
        assert not(eq(z,x) and eq(z,y)) or eq(x,y)
        counts['common_origin']+=1
        assert not eq(x,y) or eq(app(z,x),app(z,y))
        counts['RIGHT']+=1
    assert eq(0,3) and not eq(app(0,0),app(3,0))
    closed={0}
    while True:
        enlarged=closed|{app(x,y) for x,y in product(closed,repeat=2)}
        if enlarged==closed:break
        closed=enlarged
    assert closed==set(range(4))
    return {'status':'PASS','checked':counts,'LEFT_counterexample':[0,3,0],
            'generated_carrier':sorted(closed)}


def reflexivity_checks():
    cache={0:[('seed',3)]}
    def derive(t):
        if t not in cache:
            x,y=p.unpair(t-1)
            assert x<t and y<t
            proof=list(derive(x))
            formula=d.imp(d.eq(x,x),d.eq(t,t))
            proof.append(('left_congruence',x,x,y,formula))
            proof.append(('MP',len(proof)-2,len(proof)-1,d.eq(t,t)))
            cache[t]=proof
        return cache[t]
    total=0
    for t in range(257):
        proved=[]
        for row in derive(t):
            if row[0]=='seed':assert row[1]==3;value=3
            elif row[0]=='left_congruence':
                _,x,y,z,value=row
                assert value==d.imp(d.eq(x,y),d.eq(d.app(x,z),d.app(y,z)))
            else:
                _,i,j,value=row
                assert 0<=i<len(proved) and 0<=j<len(proved)
                assert proved[j]==d.imp(proved[i],value)
            proved.append(value)
        assert proved[-1]==d.eq(t,t)
        total+=len(proved)
    return {'proofs':257,'steps':total}


def main():
    old=HERE/'dense-seed-n.sites.json'
    old_hash=hashlib.sha256(old.read_bytes()).hexdigest()
    assert old_hash=='9c57120395491dde9267350a7ca3729ab484afd4b65cd3c04f4f65decc27fe1d'
    assert all(name!='congruence_right' for name,_ in axioms)
    assert axioms==[row for row in d.axioms if row[0]!='congruence_right']
    words=word_checks()
    obstruction=finite_obstruction()
    reflexivity=reflexivity_checks()
    word_dp.e.mac=mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    started=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'no-right-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    assert hashlib.sha256(old.read_bytes()).hexdigest()==old_hash
    report={'status':'NO_RIGHT_N_SOURCE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(old.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'contract':contract,
            'symbolic_command_identities':words,'finite_LEFT_obstruction':obstruction,
            'LEFT_only_reflexivity':reflexivity,'optimization_seconds':time.monotonic()-started,
            'scope':'One exact source deletion; conventional quotient calibration, no literal table yet.'}
    (HERE/'no-right-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
