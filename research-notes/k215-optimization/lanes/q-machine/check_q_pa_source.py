"""Bounded arithmetic macros, uniform symbolic AX composition and recoding."""
from pathlib import Path
from functools import lru_cache
from math import isqrt
import hashlib
import json
import re
import q_pa_driver as q

HERE = Path(__file__).resolve().parent


def pair(x,y): return (x+y)*(x+y+1)//2+y


def unpair(n):
    w = (isqrt(8*n+1)-1)//2
    y = n-w*(w+1)//2
    return w-y,y


def C(k,off,a,b):
    if isinstance(a,int) and isinstance(b,int): return k*pair(a,b)+off
    return 'C',k,off,a,b


def add(a,b):
    if a == 0: return b
    if b == 0: return a
    if isinstance(a,int) and isinstance(b,int): return a+b
    if isinstance(b,int) and isinstance(a,tuple) and a[0] == 'C':
        return C(a[1],a[2]+b,a[3],a[4])
    return 'sum',a,b


def encode(f,env,new=True):
    if isinstance(f,str): return int(f) if f.isdigit() else env[f]
    op,x,y = f
    a,b = encode(x,env,new),encode(y,env,new)
    return C(2 if op == 'A' or not new else 4,
             (3 if new else 1) if op == 'E' else 0,a,b)


@lru_cache(None)
def tau(n):
    if n == 0: return 0
    a,b = unpair(n//2)
    return C(4,3,a,b) if n%2 else C(4,0,tau(a),tau(b))


def macro(tokens,params):
    tree = q.old.q.balance([q.mac[t] for t in tokens]),('CH',None)
    rows = q.s.sites(tree)
    cfg = q.s.graph_intervals(rows)
    assert cfg == q.s.graph_arithmetic(rows)[0]
    r = [0]*9
    for k,v in params.items(): r[{'a':4,'b':5,'c':3}[k]] = v
    before = r.copy()
    at = 0
    for n in range(100000):
        (op,*args),dest = cfg[at]
        if op == 'halt':
            assert all(r[k] == before[k] for k in (0,3,4,5,8))
            assert r[2] == r[6] == r[7] == 0
            return r[1],n
        if op == 'increment': r[args[0]] += 1; at = dest[0]
        elif op == 'decrement':
            if r[args[0]]: r[args[0]] -= 1; at = dest[1]
            else: at = dest[0]
        else: at = dest[0]
    raise AssertionError('Bounded macro execution exhausted')


def main():
    cases = maximum = 0
    for a in range(5):
        for b in range(5):
            for op,k,off in [('A',2,0),('I',4,0),('E',4,3)]:
                value,n = macro(['a','b',op],{'a':a,'b':b,'c':3})
                assert value == C(k,off,a,b)
                cases += 1; maximum = max(maximum,n)
    for n in range(4):
        value,steps = macro([str(n)],{})
        assert value == n
        cases += 1; maximum = max(maximum,steps)
    assert encode(q.forbidden,{}) == 15 and encode(q.bridge,{}) == 548

    source_path = HERE/'q-pa-driver-optimized.sites.json'
    rows = json.loads(source_path.read_text())
    cfg = q.s.graph_intervals(rows)
    assert cfg == q.s.graph_arithmetic(rows)[0]
    assert [r[1:] for r in rows] == [r[1:] for r in q.s.sites(q.source)]
    assert cfg == q.s.graph_intervals(q.s.sites(q.source))
    delta = len(rows)-len(q.pa.rows)
    original_cfg = q.s.graph_intervals(q.pa.rows)
    def mapped(i):
        assert i < 503 or i >= 3658
        return i if i < 503 else i+delta
    for i in list(range(503))+list(range(3658,len(q.pa.rows))):
        j = mapped(i)
        assert rows[j][1:] == q.pa.rows[i][1:]
        expected = [503 if k == 503 else mapped(k) for k in original_cfg[i][1]]
        assert cfg[j] == [original_cfg[i][0],expected]

    # The original prefix's literal macro program, through source index503.
    reference = HERE.parent/'bb196-lean-build/pa196/PA196/Source/AXProgram.lean'
    program = reference.read_text(encoding='utf-8').split('def program : List AXMacro.Op := [',1)[1].split(']',1)[0]
    prefix = re.findall(r'\.(\w+)',program)[:29]
    assert prefix == ['push','copyH','push','copyD','cons','incT','incT',
                      'readH','push','copyH','push','copyD','cons','readD',
                      'push','copyD','cons','push','copyD','push','copyH',
                      'cons','push','copyA','push','copyH','cons','cons','cons']
    top,stack = 'old_top',[]
    regs = {'a':'selector','d':'old_d','h':'old_h'}
    def push(v):
        nonlocal top
        stack.append(top); top = v
    for op in prefix:
        if op == 'push': push(0)
        elif op.startswith('copy'): top = add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
        elif op == 'cons': top = C(4,0,stack.pop(),top)
        elif op == 'incT': top = add(top,1)
        elif op == 'readH': regs['h'] = add(regs['h'],'y')
        elif op == 'readD': regs['d'] = add(regs['d'],'x')
        else: raise AssertionError(op)
    D,H,c,u = regs['d'],regs['h'],regs['a'],'old_d'
    rho = C(4,0,C(4,0,C(4,0,H,u),D),C(4,0,C(4,0,D,H),C(4,0,c,H)))
    dummy = C(4,2,'old_h','old_d')
    assert top == rho and stack == ['old_top',dummy]
    env = {'a':D,'b':H,'c':c}
    for token in q.tokens:
        if token in env: push(env[token])
        elif token.isdigit(): push(int(token))
        else:
            top = C(2 if token == 'A' else 4,3 if token == 'E' else 0,stack.pop(),top)
    expected = [encode(f,env) for _,f in q.axioms]
    assert top == 548
    assert stack == ['old_top',dummy,rho]+expected[:-1]

    translated = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                env = dict(a=a,b=b,c=c)
                for _,f in q.old.axioms:
                    assert tau(encode(f,env,False)) == encode(f,env)
                    translated += 1
    assert tau(0) == 0 and tau(7) == 15
    assert len(q.old.axioms) == 9 and q.axioms[:-1] == q.old.axioms
    assert all(f[0] in ('I','E') for _,f in q.axioms)
    report = {'status':'PASS_Q_PA_SOURCE_COMPOSITION','bounded_macro_cases':cases,
              'maximum_macro_steps':maximum,'numeric_recoding_cases':translated,
              'uniform_nonlogical_schema_translations':9,'symbolic_prefix_operations':len(prefix),
              'symbolic_generated_nonlogical_rows':len(expected),
              'post_AX_stack_heads':11,'post_AXIOM_top_before_guard':548,
              'all_original_nonemitter_CFG_edges_preserved':True,
              'source_sha256':hashlib.sha256(source_path.read_bytes()).hexdigest(),
              'prefix_reference_sha256':hashlib.sha256(reference.read_bytes()).hexdigest(),
              'scope':'Uniform symbolic AX composition plus bounded primitive/numeric checks. '
                      'Guard and macro loop correctness use the stated inherited PA/C0 contracts; no new kernel proof.'}
    (HERE/'q-pa-source-check.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__': main()
