"""Finite-model comparisons for signed quantifier runs. This only tests logical semantics."""
from functools import lru_cache
from itertools import product

nodes, ids = [], {}
def put(*node):
    if node not in ids:
        ids[node] = len(nodes)
        nodes.append(node)
    return ids[node]

F = put("F")
atoms = [put("E", i) for i in range(3)]
def neg(f):
    return put("I", f, F)

def quantify(q, f):
    return neg(put("Q", q % 2, neg(f))) if q >= 2 else put("Q", q, f)

@lru_cache(None)
def qfree(f):
    tag, *args = nodes[f]
    return tag != "Q" and (tag != "I" or all(qfree(i) for i in args))

def update(e, x, b):
    return tuple(b if i == x else v for i, v in enumerate(e))

@lru_cache(None)
def literal(f, e):
    tag, *p = nodes[f]
    if tag == "F":
        return False
    if tag == "E":
        return (e[0] == 0, e[0] == e[1], e[1] == 2)[p[0]]
    if tag == "I":
        return not literal(p[0], e) or literal(p[1], e)
    return all(literal(p[1], update(e, p[0], b)) for b in range(3))

def strip(f, sign):
    while not qfree(f) and nodes[f][0] == "I" and nodes[f][2] == F:
        f, sign = nodes[f][1], not sign
    return f, sign

def run(f, sign):
    f, sign = strip(f, sign)
    owner, labels = sign, []
    while not qfree(f) and sign == owner:
        tag, x, body = nodes[f]
        assert tag == "Q"
        labels.append(x)
        f, sign = strip(body, sign)
    return owner, labels, f, sign

def count(f, sign=True):
    result = 0
    while True:
        _, xs, f, sign = run(f, sign)
        if not xs:
            return result
        result += 1

def apply_move(e, labels, move):
    for i, x in enumerate(labels):
        e = update(e, x, move[i] if i < len(move) else 0)
    return e

@lru_cache(None)
def game(f, e, sign, rounds):
    owner, labels, child, sign2 = run(f, sign)
    if not labels:
        return literal(child, e) == sign2
    if not rounds:
        return False
    outcomes = (game(child, apply_move(e, labels, mv), sign2, rounds - 1)
                for mv in product(range(3), repeat=len(labels)))
    return all(outcomes) if owner else any(outcomes)

def main():
    a, b, c = atoms
    comparisons = 0
    for matrix in (a, neg(b), put("I", a, c), put("I", neg(c), b)):
        for n in range(5):
            for qs in product(range(4), repeat=n):
                f = matrix
                for q in qs:
                    f = quantify(q, f)
                depth = count(f)
                assert depth == count(f, False)
                for e in product(range(3), repeat=2):
                    for sign in (False, True):
                        for j in (depth, depth + 1):
                            assert game(f, e, sign, j) == (literal(f, e) == sign)
                            comparisons += 1
    f = b
    for i in range(81):
        f = quantify(2 + i % 2, f)
    owner, xs, _, _ = run(f, True)
    assert not owner and len(xs) == 81 and count(f) == 1
    for h in range(3):
        for tail in ((), (1,), (0, 2, 1), (2, 0)):
            assert apply_move((1, 2), xs, (h, *tail)) == apply_move(update((1, 2), xs[0], h), xs[1:], tail)
    v = 2
    for _ in range(18):
        v *= v
    assert v.bit_length() == 262145
    print(f"{comparisons} truth/stability comparisons; 81 existential binders in one run; 12 splits; 262145-bit square result")

if __name__ == "__main__":
    main()
