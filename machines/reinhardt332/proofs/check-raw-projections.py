"""Evaluate the three-register coordinate formulas on raw pair codes with duplicates."""
from itertools import product

# A formula is a tagged tree whose variables are exactly the names 0, 1, 2.
def has(x, y): return ("in", x, y)
def equal(x, y): return ("eq", x, y)
def neg(p): return ("not", p)
def both(p, q): return ("and", p, q)
def implies(p, q): return neg(both(p, neg(q)))
def exists(x, p): return ("ex", x, p)
def every(x, p): return neg(exists(x, neg(p)))

def scratch(x, y):
    assert x != y
    return 3 - x - y

def common(t, x):
    u = scratch(t, x)
    return both(exists(u, has(u, t)), every(u, implies(has(u, t), has(x, u))))

def union(t, x):
    u = scratch(t, x)
    return exists(u, both(has(u, t), has(x, u)))

def second(t, x):
    y = scratch(t, x)
    all_common = every(y, implies(union(t, y), common(t, y)))
    return both(union(t, x), implies(common(t, x), all_common))

def unique(t, pred):
    x, y = [i for i in range(3) if i != t]
    return both(exists(x, pred(t, x)),
                every(x, every(y, implies(both(pred(t, x), pred(t, y)), equal(x, y)))))

def valid(t):
    return both(unique(t, common), unique(t, second))

def interpret(p, env, members):
    op, *args = p
    if op == "in": return env[args[0]] in members[env[args[1]]]
    if op == "eq": return env[args[0]] == env[args[1]]
    if op == "not": return not interpret(args[0], env, members)
    if op == "and": return all(interpret(q, env, members) for q in args)
    if op != "ex": raise ValueError(op)
    x, q = args
    return any(interpret(q, env[:x] + (v,) + env[x+1:], members) for v in range(len(members)))

def run():
    # 0,1 are distinct raw objects with the same empty extension. Allocate
    # multiple literal singletons and doubletons and two copies of every pair.
    members = [set(), set()]
    def make(extension):
        members.append(set(extension))
        return len(members)-1
    inners = {key: [make(key), make(key)] for key in [(0,), (1,), (0,1)]}
    cases = [(x, y, a, b) for x, y in product(range(2), repeat=2)
             for a in inners[(x,)] for b in inners[tuple(sorted({x,y}))]]
    count = diagonal_duplicates = 0
    for x,y,a,b in cases:
        # The pair is the last object in this model. Its members are exactly a,b.
        t = make([a,b])
        assert interpret(valid(0), (t,0,0), members)
        for pred, want in [(common,x),(second,y)]:
            assert {v for v in range(len(members)) if interpret(pred(0,1), (t,v,0), members)} == {want}
        diagonal_duplicates += int(x == y and a != b)
        count += 1
        members.pop()
    print(f"{count} raw pair codes checked, including {diagonal_duplicates} diagonal doubletons")

if __name__ == "__main__": run()
