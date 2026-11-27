"""One source probe: I=2*pair, E=2*pair+3, dense terms unchanged."""
from pathlib import Path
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
mac['I']=q.pair2
mac['E']=(q.pair2,q.sp.serial([q.inc]*3))
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([mac[t] for t in tokens])
PREFIX_CONS=[(197,224),(264,291),(343,370),(422,449),(449,476),(476,503)]
MP_CONS=(3733,3760)
edits={(50,131):q.mac['3'],(503,3658):emitter,
       **{span:q.pair2 for span in PREFIX_CONS+[MP_CONS]}}


def mapped(i):
    delta=0
    for (lo,hi),block in sorted(edits.items()):
        if i<lo:break
        if i<hi:
            assert i==lo,('Interior target into changed macro',i,lo,hi)
            return i+delta
        delta+=q.sp.size(block)-(hi-lo)
    return i+delta


def encode(f,env):
    if isinstance(f,str):return int(f) if f.isdigit() else env[f]
    op,a,b=f
    return p.C(1 if op=='A' else 2,1 if op=='A' else 3 if op=='E' else 0,
               encode(a,env),encode(b,env))


def n1(t):
    return encode(g.guarded,{'a':t}) if isinstance(t,int) else w.I(w.Code('head',('binary_P',t)),1)


def gate(c,D,H):
    x,y=g.different(c,D),g.different(c,H)
    if x is False or y is False:return 0
    if x is True and y is True:return n1(D)
    return w.Code('gate',(c,D,H))


def binary_residues(a):
    if isinstance(a,int):return {a%2}
    if a.kind in ('I','rho','gate'):return {0}
    return {0,1}


def word_checks():
    w.M=7
    w.residues=binary_residues
    w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(5,0,-1)]+[w.Code('rho',(D,c,H,d)),3]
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
    assert w.run(w.DISCARD+[w.AX(0,0,0)]+[w.SHIFT]*8,(t,stack,0,0))==(3,stack,0,0)
    checks+=1
    for x in (0,1,17,w.var('arbitrary_x')):
        word=w.DISCARD+[w.AX(g.successor(x),x,0)]+w.pops(8)
        assert w.run(word,(t,stack,0,0))==(n1(x),stack,0,0)
        checks+=1
    assert n1(0)==44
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


def composition(rows):
    graph=q.s.graph_intervals(rows)
    assert graph==q.s.graph_arithmetic(rows)[0]
    before=q.s.graph_intervals(q.pa.rows)
    preserved=0
    for i in range(len(q.pa.rows)):
        if any(lo<=i<hi for lo,hi in edits):continue
        j=mapped(i)
        assert rows[j][1:]==list(q.pa.rows[i][1:]) or rows[j][1:]==q.pa.rows[i][1:]
        assert graph[j]==[before[i][0],[mapped(k) for k in before[i][1]]]
        preserved+=1
    top,stack=3,['old_top']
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
        elif op=='cons':top=p.C(2,0,stack.pop(),top)
        elif op=='readH':regs['h']=p.add(regs['h'],'y')
        elif op=='readD':regs['d']=p.add(regs['d'],'x')
        else:raise AssertionError(op)
    D,H,c=regs['d'],regs['h'],regs['a']
    rho=p.C(2,0,p.C(2,0,p.C(2,0,H,'old_d'),D),p.C(2,0,p.C(2,0,D,H),p.C(2,0,c,H)))
    assert top==rho and stack==['old_top',3]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:push(env[token])
        elif token.isdigit():push(int(token))
        else:top=p.C(1 if token=='A' else 2,1 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    assert top==encode(g.guarded,env)
    assert stack==['old_top',3,rho]+[encode(f,env) for _,f in axioms[:-1]]
    return {'uniform_rows':6,'heads_before_saved_top':7,'initial_slot_seed':3,
            'implication_multiplier':2,'equality_multiplier':2,'equality_offset':3,
            'prefix_formula_constructors':PREFIX_CONS,'MP_formula_constructor':MP_CONS,
            'unchanged_outside_instructions':preserved,'N1_zero_instance':44,
            'stack_term_and_command_pairing_unchanged':True}


def run_mp(graph,t,stack,d,h,offset,tail):
    regs=[7,t,stack,11,d,h,0,0,p.pair(offset,tail)]
    at=mapped(3693)
    for steps in range(100000):
        if at==mapped(25):return regs,steps
        (op,*args),dest=graph[at]
        if op=='increment':regs[args[0]]+=1;at=dest[0]
        elif op=='decrement':
            if regs[args[0]]:regs[args[0]]-=1;at=dest[1]
            else:at=dest[0]
        elif op in ('jump','identity'):at=dest[0]
        else:raise AssertionError(('Unexpected MP op',op))
    raise AssertionError('MP bound exhausted')


def main():
    prior=HERE/'prefix-seed-n.sites.json'
    old_hash=hashlib.sha256(prior.read_bytes()).hexdigest()
    assert old_hash=='d314395efe4bad1a6bba13e8de4976f3839522f7c50706c7fafb58d73df7bdc2'
    for lo,hi in PREFIX_CONS+[MP_CONS]:
        assert q.pa.flat(q.pa.tree)[lo:hi]==q.pa.flat(q.pa.mac['I'])
    assert mac['A']==n.mac['A']
    p.q.mac=mac
    for a,b in product(range(7),repeat=2):
        assert p.macro(['a','b','I'],{'a':a,'b':b,'c':13})[0]==2*p.pair(a,b)
        assert p.macro(['a','b','E'],{'a':a,'b':b,'c':13})[0]==2*p.pair(a,b)+3
    words=word_checks()
    source=q.sp.apply_closed_splices(q.pa.tree,edits)
    word_dp.e.mac=mac
    started=time.monotonic()
    opt=word_dp.optimize(source,mapped(503),mapped(503)+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    rows=q.s.sites(opt)
    assert [r[1:] for r in rows]==[r[1:] for r in q.s.sites(source)]
    assert q.s.graph_intervals(rows)==q.s.graph_intervals(q.s.sites(source))
    contract=composition(rows)
    graph=q.s.graph_intervals(rows)
    cases=maximum=0
    for t,d,offset in product(range(3),repeat=3):
        expected=2*p.pair(t,d+offset)
        for h in sorted({0,expected,expected+1,2*expected}):
            for stack in (0,2):
                result,steps=run_mp(graph,t,stack,d,h,offset,1)
                yes=expected==h
                assert result==[7,d+offset if yes else 0,p.pair(0,stack) if yes else stack,11,d+offset,0,0,0,1]
                cases+=1;maximum=max(maximum,steps)
    raw=q.s.compact(rows)
    (HERE/'binary-formula-n.sites.json').write_bytes(raw)
    report={'status':'BINARY_FORMULA_N_SOURCE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(prior.read_text()))),
            'new_metrics':q.s.metrics(opt),'contract':contract,'symbolic_command_identities':words,
            'actual_formula_macro_cases':98,'actual_complete_MP_cases':cases,'maximum_MP_steps':maximum,
            'optimization_seconds':time.monotonic()-started,
            'scope':'Source/CFG/MP semantics only; modified MP requires new native startup and runtime checks.'}
    (HERE/'binary-formula-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    assert hashlib.sha256(prior.read_bytes()).hexdigest()==old_hash
    print(json.dumps(report))


if __name__=='__main__':main()
