"""Bounded checks for adjunction source contracts and a Q/PA-minus separator."""
from pathlib import Path
from itertools import product
import json
import adjunction_price as a
import check_q_pa_source as p
import check_q_pa_words as w

HERE = Path(__file__).resolve().parent


def plus(x,y):
    tx, vx = x
    ty, vy = y
    if ty == 'N':
        return tx, vx+vy
    return 'Z', vy if tx == 'N' else vx+vy


def times(x,y):
    tx, vx = x
    ty, vy = y
    if ty == 'N':
        if vy == 0:
            return 'N', 0
        return tx, vx*vy
    return 'Z', vx*vy


def successor(x):
    return x[0], x[1]+1


def main():
    # No old module is edited: select this experiment's macro in memory.
    p.q.mac = a.mac
    macro_cases = maximum = 0
    for x,y in product(range(7), repeat=2):
        value, steps = p.macro(['a','b','A'], {'a':x,'b':y,'c':11})
        assert value == 2*p.pair(x,y)+2
        macro_cases += 1
        maximum = max(maximum,steps)

    # Eight theory/equality heads plus rho8 and dummy2.
    w.M = 10
    w.heads = lambda D,H,c,d,h: [w.Code('head',(j,D,H,c)) for j in range(8,0,-1)] + [w.Code('rho',(D,c,H,d)),2]
    w.POP = [w.AX(0,0,0)]+[w.SHIFT]*(w.M+2)
    w.PUSH = [w.AX(0,0,0)]+[w.SHIFT]*w.M+[w.MP(0)]
    w.DISCARD = [w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*(w.M+1)+[w.MP(0)]
    t,stack,d,h,b,D,H,c,ante = [w.var(n) for n in ('t','stack','d','h','b','D','H','c','ante')]
    assert w.run(w.POP,(t,w.cons(ante,stack),d,h)) == (t,stack,0,ante)
    assert w.run(w.PUSH,(t,stack,d,h)) == (0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0)) == (0,stack,0,0)
    checks = 3
    for j in range(1,9):
        word = w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(w.M-j)
        assert w.run(word,(t,stack,0,0)) == (w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks += 1
    assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(w.M+1),(t,stack,0,0)) == (548,stack,0,0)
    checks += 1
    for u in (0,w.var('u',positive=True)):
        x = w.var('x')
        word = w.DISCARD+([] if u == 0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*w.M+w.POP
        assert w.run(word,(t,stack,0,0)) == (w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks += 1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word = [w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(w.M+2)
        assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),stack)),0,0)) == (None if ant == 1 else (b,stack,0,0))
        checks += 1

    # Infinite model is N disjoint union a copy Z. The test is bounded;
    # the accompanying note proves the case formulas for arbitrary inputs.
    sample = [('N',n) for n in range(6)]+[('Z',n) for n in range(-5,6)]
    zero = ('N',0)
    model_cases = 0
    for x in sample:
        assert successor(x) != zero
        if x != zero:
            pred = x[0],x[1]-1
            assert successor(pred) == x
        assert plus(x,zero) == x and times(x,zero) == zero
        for y in sample:
            assert (successor(x)==successor(y)) == (x==y)
            assert plus(x,successor(y)) == successor(plus(x,y))
            assert times(x,successor(y)) == plus(times(x,y),x)
            model_cases += 1
    assert plus(('N',1),('Z',0)) == ('Z',0)
    assert plus(('Z',0),('N',1)) == ('Z',1)
    report = {'status':'PASS_BOUNDED_ADJUNCTION_SOURCE_CONTRACTS',
              'new_application_macro_cases':macro_cases, 'maximum_macro_steps':maximum,
              'symbolic_command_identities':checks, 'stack_heads':w.M,
              'pop_shifts':w.M+2, 'push_shifts':w.M, 'discard_shifts':w.M+1,
              'Q_countermodel_pair_cases':model_cases,
              'counterexample':'1+z0=z0, z0+1=z1, with z0!=z1',
              'scope':'Bounded source checks and an explicit infinite Q-model formula; no binary allocation or kernel proof.'}
    (HERE/'adjunction-source-check.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':
    main()
