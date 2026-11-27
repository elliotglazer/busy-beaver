"""One dense-term-code variant of the independently reviewed reflexivity seed."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import hashlib
import json
import time
import seed_reflexivity_n as seed
import word_dp

HERE=Path(__file__).resolve().parent
g,q,a,p=seed.g,seed.q,seed.a,seed.p
w=g.w
axioms=seed.axioms
shortened=0


def pair_one(t):
    global shortened
    if t==q.four:
        shortened+=1
        return q.inc
    return t if q.s.leaf(t) else tuple(pair_one(c) for c in t)


mac=dict(a.mac)
mac['A']=q.sp.serial([pair_one(q.pa.mac['I']),q.inc])
assert shortened==1
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([mac[t] for t in tokens])


def app(x,y):return p.pair(x,y)+1
eq,imp=seed.eq,seed.imp


@lru_cache(None)
def forward_term(t):
    if t==0 or t%2:return 0
    x,y=p.unpair((t-2)//2)
    assert x<t and y<t
    return app(forward_term(x),forward_term(y))


@lru_cache(None)
def backward_term(t):
    if t==0:return 0
    x,y=p.unpair(t-1)
    assert x<t and y<t
    return seed.app(backward_term(x),backward_term(y))


@lru_cache(None)
def forward_formula(f):
    if f==0:return 0
    if f%4==0:
        x,y=p.unpair(f//4)
        return imp(forward_formula(x),forward_formula(y))
    if f%4==3:
        x,y=p.unpair((f-3)//4)
        return eq(forward_term(x),forward_term(y))
    return f


def encode(f,env):
    if isinstance(f,str):return int(f) if f.isdigit() else env[f]
    op,x,y=f
    return p.C(1 if op=='A' else 4,1 if op=='A' else 3 if op=='E' else 0,
               encode(x,env),encode(y,env))


def n1(t):
    return encode(g.guarded,{'a':t}) if isinstance(t,int) else w.I(w.Code('head',('P',t)),1)


def gate(c,D,H):
    x,y=g.different(c,D),g.different(c,H)
    if x is False or y is False:return 0
    if x is True and y is True:return n1(D)
    return w.Code('gate',(c,D,H))


def word_checks():
    w.M=9
    w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(7,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
    w.gate=gate
    w.POP=[w.AX(0,0,0)]+[w.SHIFT]*11
    w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*9+[w.MP(0)]
    w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*10+[w.MP(0)]
    t,stack,d,h,b,D,H,c,z=[w.var(n) for n in ('t','stack','d','h','b','D','H','c','z')]
    assert w.run(w.POP,(t,w.cons(z,stack),d,h))==(t,stack,0,z)
    assert w.run(w.PUSH,(t,stack,d,h))==(0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
    checks=3
    for j in range(1,8):
        word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(9-j)
        assert w.run(word,(t,stack,0,0))==(w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks+=1
    for x in (0,1,17,w.var('arbitrary_x')):
        word=w.DISCARD+[w.AX(g.successor(x),x,0)]+w.pops(10)
        assert w.run(word,(t,stack,0,0))==(n1(x),stack,0,0)
        checks+=1
    assert n1(0)==148
    for u in (0,w.var('u',positive=True)):
        x=w.var('offset')
        word=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*9+w.POP
        assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks+=1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*11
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
    assert len(stack)-1==9
    return {'uniform_rows':8,'heads_before_saved_top':9,'reflexivity_output':3,
            'relative_false':7,'bridge_instance':148,'machine_goal':1,
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^10',
            'all_unaffected_word_and_CFG_edges_preserved':True}


def main():
    old=HERE/'guarded-n.sites.json'
    assert hashlib.sha256(old.read_bytes()).hexdigest()=='18a53543722209f388e729776f009ada7bf16b7022c613a479e84863eafdfd9d'
    for t in range(257):
        assert forward_term(backward_term(t))==t
        assert backward_term(forward_term(t))==seed.collapse(t)
    instances=0
    for values in product(range(5),repeat=3):
        env=dict(zip(('a','b','c'),values))
        newenv={k:forward_term(v) for k,v in env.items()}
        for _,f in axioms:
            assert forward_formula(g.encode(f,env))==encode(f,newenv)
            instances+=1
    assert forward_formula(15)==7 and forward_formula(548)==148
    assert all(forward_formula(n)==n for n in (0,1,2,3))
    p.q.mac=mac
    macro_cases=maximum=0
    for x,y in product(range(7),repeat=2):
        value,steps=p.macro(['a','b','A'],{'a':x,'b':y,'c':13})
        assert value==app(x,y)
        macro_cases+=1
        maximum=max(maximum,steps)
    word_dp.e.mac=mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    start=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'dense-seed-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    words=word_checks()
    report={'status':'DENSE_SEED_N_SOURCE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(old.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'contract':contract,
            'inverse_term_translation_cases':257,'schema_translation_cases':instances,
            'macro_cases':macro_cases,'maximum_macro_steps':maximum,
            'symbolic_command_identities':words,'optimization_seconds':time.monotonic()-start,
            'scope':'One source encoding experiment; no literal table or new kernel theorem.'}
    (HERE/'dense-seed-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
