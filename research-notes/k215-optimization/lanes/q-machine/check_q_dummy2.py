"""Uniform source/command contract for replacing inert U by constant2."""
from pathlib import Path
import hashlib
import json
import q_pa_driver as q
import check_q_pa_words as w
import check_q_pa_source as p

HERE = Path(__file__).resolve().parent


def main():
    # Only AX's dummy output changes. All other command operations and words
    # are imported unchanged from the accepted Q233 symbolic calculation.
    old_heads = w.heads
    w.heads = lambda D,H,c,d,h: old_heads(D,H,c,d,h)[:-1]+[2]
    t,stack,d,h,a,D,H,c,b = [w.var(n) for n in ('t','stack','d','h','a','D','H','c','b')]
    assert w.run(w.POP,(t,w.cons(a,stack),d,h)) == (t,stack,0,a)
    assert w.run(w.PUSH,(t,stack,d,h)) == (0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0)) == (0,stack,0,0)
    identities = 3
    for j in range(1,10):
        word = w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(w.M-j)
        assert w.run(word,(t,stack,0,0)) == (w.heads(D,H,c,0,0)[j-1],stack,0,0)
        identities += 1
    assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(w.M+1),(t,stack,0,0)) == (548,stack,0,0)
    identities += 1
    for u in (0,w.var('positive_u',positive=True)):
        x = w.var('x')
        word = w.DISCARD+([] if u == 0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*w.M+w.POP
        assert w.run(word,(t,stack,0,0)) == (w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        identities += 1
    for antecedent in (0,1,w.var('a>=2',positive=True)):
        word = [w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(w.M+2)
        state = (0,w.cons(antecedent,w.cons(w.I(antecedent,b),stack)),0,0)
        assert w.run(word,state) == (None if antecedent == 1 else (b,stack,0,0))
        identities += 1

    # Stronger bounded check than the earlier clean-zero push test: all nine
    # registers can be dirty except the two scratch registers. The literal
    # constant2 block must preserve parameters, proof stream and old stack.
    block = q.mac['2'],('CH',None)
    rows = q.s.sites(block)
    cfg = q.s.graph_intervals(rows)
    assert cfg == q.s.graph_arithmetic(rows)[0]
    cases = 0
    for old_top in range(4):
        for old_stack in range(4):
            r = [11,old_top,old_stack,7,5,9,0,0,13]
            before = r.copy()
            at = 0
            for tick in range(100000):
                (op,*args),dest = cfg[at]
                if op == 'halt': break
                if op == 'increment':r[args[0]]+=1;at=dest[0]
                elif op == 'decrement':
                    if r[args[0]]:r[args[0]]-=1;at=dest[1]
                    else:at=dest[0]
                else:at=dest[0]
            else:raise AssertionError('Bounded constant2 push failed')
            before[1],before[2] = 2,p.pair(old_top,old_stack)
            assert r == before
            cases += 1

    # Symbolic execution of the still-literal old prefix AFTER U. It now
    # starts at (top2, stack old_top) with all c,d,h and both unread fields
    # unchanged, exactly the old macro's preservation interface.
    top,values = 2,['old_top']
    regs = {'a':'selector','d':'old_d','h':'old_h'}
    operations = ['readH','push','copyH','push','copyD','cons','readD',
                  'push','copyD','cons','push','copyD','push','copyH',
                  'cons','push','copyA','push','copyH','cons','cons','cons']
    def push(v):
        nonlocal top
        values.append(top);top=v
    for op in operations:
        if op == 'push':push(0)
        elif op.startswith('copy'):top=p.add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
        elif op == 'cons':top=p.C(4,0,values.pop(),top)
        elif op == 'readH':regs['h']=p.add(regs['h'],'y')
        elif op == 'readD':regs['d']=p.add(regs['d'],'x')
    D,H,c,u = regs['d'],regs['h'],regs['a'],'old_d'
    rho = p.C(4,0,p.C(4,0,p.C(4,0,H,u),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    assert top == rho and values == ['old_top',2]
    env = {'a':D,'b':H,'c':c}
    for token in q.tokens:
        if token in env:push(env[token])
        elif token.isdigit():push(int(token))
        else:top=p.C(2 if token == 'A' else 4,3 if token == 'E' else 0,values.pop(),top)
    expected = [p.encode(f,env) for _,f in q.axioms]
    assert top == 548 and values == ['old_top',2,rho]+expected[:-1]
    source = HERE/'q-pa-dummy2.sites.json'
    report = {'status':'PASS_CONSTANT2_AX_AND_COMMANDS','symbolic_command_identities':identities,
              'dirty_register_push_cases':cases,'preserved_later_prefix_operations':len(operations),
              'post_AX_stack':'[Q9,...,Q1,rho8,2,old_top] ++ old_stack',
              'unchanged_rho8_inputs':True,'heads':11,'pop_shifts':13,'push_shifts':11,'discard_shifts':12,
              'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
              'scope':'Exact closed-block and symbolic composition checks with inherited push/guard/runtime contracts. No kernel theorem.'}
    (HERE/'q-pa-dummy2-check.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':main()
