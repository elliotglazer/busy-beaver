"""Bounded checks for the joint finite-object chart on the archived 49 clauses."""
from itertools import product
from object_chart import ARITY, Closure, Objects, RULES, check_proof, decode_fragment, encode_fragment, variables
from horn import obj, q
from horn_blank import reference
from descriptor_encoder import encode


def tree_word(root):
    nodes = []
    known = {}
    def visit(tree):
        node = (tree[0], *(visit(c) for c in tree[1:]))
        if node not in known:
            known[node] = len(nodes)
            nodes.append(node)
        return known[node]
    visit(root)
    return encode_fragment(nodes)


def merged(words):
    domain = Objects()
    for word in words:
        assert domain.add_word(word) is not None
    return domain, Closure(domain).run()


def find(domain, tree):
    return domain.ids[(tree[0], *(find(domain, c) for c in tree[1:]))]


def naive_closure(domain):
    instances = []
    choices = range(len(domain.nodes))
    for _, head, premises in RULES:
        names = sorted(variables(head).union(*(variables(p) for p in premises)))
        for args in product(choices, repeat=len(names)):
            env = dict(zip(names, args))
            try:
                instances.append((domain.instance(head, env), tuple(domain.instance(p, env) for p in premises)))
            except KeyError:
                pass
    active = set()
    while True:
        old = len(active)
        for fact, premises in instances:
            if all(p in active for p in premises):
                active.add(fact)
        if len(active) == old:
            return active


def check():
    # A valid acyclic object fragment, malformed tag, and forward reference.
    empty = encode_fragment([])
    assert decode_fragment(empty) == []
    assert decode_fragment(0) is None and decode_fragment(int("11111", 2)) is None
    assert decode_fragment(int("100011", 2)) is None
    tiny, chart = merged([encode_fragment([("Z",), ("E", 0, 0), ("F",), ("I", 2, 1)])])
    oracle = naive_closure(tiny)
    total = 0
    for name in ("Th", "Ne", "NT", "NF", "ST", "SF"):
        for args in product(range(len(tiny.nodes)), repeat=ARITY[name]):
            fact = (name, *args)
            got = fact in chart.derived if name == "Th" else chart.local(fact) is not None
            assert got == (fact in oracle), fact
            total += 1

    a, b, c = q.EQ_AXIOMS[0], q.Q_AXIOMS[0], q.Q_AXIOMS[1]
    p = q.Imp(b, a)
    goal = obj(q.Imp(c, p))
    words = [tree_word(obj(q.Imp(a, p))), tree_word(obj(q.Imp(p, q.Imp(c, p))))]
    for word in words:
        domain, chart = merged([word])
        try:
            member = find(domain, goal)
        except KeyError:
            continue
        assert chart.proof(("Th", member)) is None
    outputs = []
    for word in words:
        desc, _, fuel = encode(bin(word)[3:])
        outputs.append(reference(desc, fuel))
    domain, chart = merged(outputs)
    fact = ("Th", find(domain, goal))
    proof = chart.proof(fact)
    assert check_proof(domain, proof, fact)
    assert chart.proof(("Th", domain.ids[("F",)])) is None
    print(f"{total} oracle decisions, cross-fragment theorem in {len(proof)} rows, {len(domain.nodes)} objects")

    zz = q.Eq(q.Z, q.Z)
    domain, chart = merged([tree_word(obj(q.Imp(a, zz)))])
    ui_fact = ("Th", find(domain, obj(zz)))
    proof = chart.proof(ui_fact)
    assert check_proof(domain, proof, ui_fact)
    assert any(RULES[rule][0] == "UI" for rule, _, _ in proof)
    print(f"UI term selection and MP recovered in {len(proof)} shared rows")

    depth = 100
    nodes = [("F",)] + [("I", i, i) for i in range(depth)]
    nodes.append(("I", 0, depth))
    domain, chart = merged([encode_fragment(nodes)])
    large_fact = ("Th", len(domain.nodes) - 1)
    proof = chart.proof(large_fact)
    assert check_proof(domain, proof, large_fact)
    assert len(proof) == 1 and RULES[proof[0][0]][0] == "EF"
    print(f"depth-{depth} doubled object checked without expanding its 2^{depth} leaves")


if __name__ == "__main__":
    check()
