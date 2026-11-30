"""Test three-register source translations with disjoint equality-witness ranges."""
from collections import deque
from functools import cache
from itertools import product
def i(a, b): return ('I', a, b)

MEM = ('Mem', 0, 1)
EQ10, EQ20 = ('Eq', 1, 0), ('Eq', 2, 0)
ALL = range(3)
M00 = ('Mem', 0, 0)
F = ('Q', 0, M00)

def neg(p): return i(p, F)
def conj(p, q): return neg(i(p, neg(q)))
def ex(v, p): return neg(('Q', v, neg(p)))

def iff(p, q):
    return conj(i(p, q), i(q, p))

def approx(a, b):
    if a == b:
        return i(F, F)
    # B02 compares outgoing membership against every possible right operand.
    b02 = ('Q', 1, iff(MEM, ex(0, conj(EQ20, MEM))))
    c12 = ex(0, conj(EQ10, b02))
    c01 = ex(2, conj(b02, c12))
    return {(0, 2): b02, (1, 2): c12, (0, 1): c01}[tuple(sorted((a, b)))]

def translate_member(a, b):
    names = tuple(ALL)
    queue = deque([(names, [])])
    seen = {names}
    while queue:
        names, path = queue.popleft()
        if names[:2] == (a, b):
            term = MEM
            for dst, src in reversed(path):
                term = ex(dst, conj(approx(dst, src), term))
            return term
        for dst, src in product(ALL, repeat=2):
            updated = list(names)
            updated[dst] = updated[src]
            updated = tuple(updated)
            if updated not in seen:
                seen.add(updated)
                queue.append((updated, path + [(dst, src)]))
    raise AssertionError((a,b))

@cache
def free_and_check(f):
    op, a, b = f
    if op == 'Q':
        assert a in ALL
        return free_and_check(b) - {a}
    if op == 'I':
        return free_and_check(a) | free_and_check(b)
    assert f in (M00, EQ10, EQ20, MEM)
    return {a,b}

def trial(rel, size):
    domain = range(2 * size)
    def mem(a,b): return bool(rel & (1 << ((a//2)*size+b//2)))
    @cache
    def evaluate(f, env):
        op, a, b = f
        if op == 'Mem': return mem(env[a],env[b])
        if op == 'Eq':
            return env[a]//2 == env[b]//2 and env[b]%2 == a-1
        if op == 'I': return not evaluate(a,env) or evaluate(b,env)
        return all(evaluate(b,env[:a]+(v,)+env[a+1:]) for v in domain)
    cases=0
    for a,b in product(ALL,repeat=2):
        eq,m=approx(a,b),translate_member(a,b)
        assert free_and_check(eq) <= {a,b} and free_and_check(m) <= {a,b}
        for env in product(domain,repeat=3):
            assert evaluate(eq,env) == (env[a]//2 == env[b]//2)
            assert evaluate(m,env) == mem(env[a],env[b])
            cases += 2
    # On identical representatives the shared-target shortcut would fail.
    assert not evaluate(ex(0,conj(EQ10,EQ20)),(0,0,0))
    evaluate.cache_clear()
    return cases

if __name__=='__main__':
    models=[(r,2) for r in range(16) if r%4!=r//4 and r&9 != 9]
    models.extend([(84,3), (98,3)])
    count=sum(trial(r,n) for r,n in models)
    print(f'{len(models)} finite structures, {count} assignment checks')
