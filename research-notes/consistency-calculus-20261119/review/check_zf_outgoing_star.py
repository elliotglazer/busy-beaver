"""Independent finite replay of the exact emitted gate in the outgoing-star model.
No worker code is imported. This supplements, not replaces, the uniform ZF proof.
"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / "review/zf-emitter-reference/AXSymbolicResult.lean"
src = PIN.read_text(encoding="utf-8")
raw = src.split("def actualResult : Store := ⟨", 1)[1].split(",", 1)[0]
tokens = re.findall(r"\(|\)|\.\w+|\d+", raw)

def parse(pos):
    if tokens[pos] != "(":
        return tokens[pos], pos + 1
    args = []
    pos += 1
    while tokens[pos] != ")":
        arg, pos = parse(pos)
        args.append(arg)
    return tuple(args), pos + 1

expr, end = parse(0)
assert end == len(tokens)
names = {
    (".atom", "1"): "a",
    (".add", (".atom", "3"), (".atom", "4")): "h",
    (".add", (".atom", "2"), (".atom", "5")): "d",
}

def decode(t):
    if t == (".atom", "1"):
        return ("R",)
    if isinstance(t, tuple) and t[0] == ".im":
        return ("imp", decode(t[1]), decode(t[2]))
    k = 0
    while isinstance(t, tuple) and t[0] == ".succ":
        k += 1
        t = t[1]
    if t == ".zero" and k == 1:
        return ("false",)
    assert isinstance(t, tuple) and t[0] == ".im", (k, t)
    if k == 2:
        return ("all", names[t[2]], decode(t[1]))
    assert k in (1, 3), (k, t)
    return ("mem" if k == 1 else "eq", names[t[1]], names[t[2]])

gate = decode(expr)

def pretty(t):
    op = t[0]
    if op == "R":
        return "R"
    if op == "false":
        return "False"
    if op == "imp":
        return "(" + pretty(t[1]) + " -> " + pretty(t[2]) + ")"
    if op == "all":
        return "(all " + t[1] + ". " + pretty(t[2]) + ")"
    return "(" + t[1] + (" in " if op == "mem" else " E ") + t[2] + ")"

# D0 contains one distinguished element. Higher domains are exactly the
# finite columns specified in the paper, represented by masks and one bit.
domains = [(None,)]
full = [0]
for n in range(1, 3):
    columns = []
    ranges = [range(1 << len(domains[i])) for i in range(n)]
    for masks in product(*ranges):
        for bit in (0, 1):
            if masks[0] & 1:
                if bit != 1 or any(not (masks[i] >> full[i]) & 1
                                   for i in range(1, n)):
                    continue
            columns.append((masks, bit))
    domains.append(tuple(columns))
    full.append(domains[n].index((tuple((1 << len(domains[i])) - 1
                                        for i in range(n)), 1)))
assignments = list(product(*(range(len(d)) for d in domains)))

def member(i, x, j, y):
    if j == 0:
        return i > 0
    masks, bit = domains[j][y]
    return bool((masks[i] >> x) & 1) if i < j else bool(bit)

def equal(i, x, j, y):
    return i == 0 and (j == 0 or y == full[j])

def specialize(t, a, d, h):
    mapping = {"a": a, "d": d, "h": h}
    if t[0] in ("R", "false"):
        return t
    if t[0] == "imp":
        return ("imp", specialize(t[1], a, d, h), specialize(t[2], a, d, h))
    if t[0] == "all":
        return ("all", mapping[t[1]], specialize(t[2], a, d, h))
    return (t[0], mapping[t[1]], mapping[t[2]])

def evaluator(a, relation):
    lower = list(product(*(range(len(domains[i])) for i in range(a))))
    relmap = dict(zip(lower, relation))
    @lru_cache(None)
    def evaluate(t, env):
        op = t[0]
        if op == "R":
            return relmap[env[:a]]
        if op == "false":
            return False
        if op == "imp":
            return not evaluate(t[1], env) or evaluate(t[2], env)
        if op == "all":
            i = t[1]
            return all(evaluate(t[2], env[:i] + (x,) + env[i + 1:])
                       for x in range(len(domains[i])))
        i, j = t[1:]
        return (member if op == "mem" else equal)(i, env[i], j, env[j])
    return evaluate

gate_cases = 0
schemas = []
for a in range(3):
    arity = 1
    for i in range(a):
        arity *= len(domains[i])
    relations = [(True,)] if a == 0 else product((False, True), repeat=arity)
    for relation in relations:
        ev = evaluator(a, relation)
        for d, h in product(range(3), repeat=2):
            if a in (d, h):
                continue  # collision returns true code zero
            concrete = specialize(gate, a, d, h)
            for env in assignments:
                assert ev(concrete, env), (a, d, h, relation, env)
                gate_cases += 1
            schemas.append({"a": a, "d": d, "h": h,
                            "relation": relation, "assignments": len(assignments)})

# H3: E(h,d) -> (M(a,h) -> M(a,d)).
# H4: M(h,d) -> (E(h,a) -> M(a,d)).
heads_checked = 0
for a, d, h in product(range(3), repeat=3):
    for env in assignments:
        assert (not equal(h, env[h], d, env[d])
                or not member(a, env[a], h, env[h])
                or member(a, env[a], d, env[d]))
        assert (not member(h, env[h], d, env[d])
                or not equal(h, env[h], a, env[a])
                or member(a, env[a], d, env[d]))
        heads_checked += 2
restricted_witnesses = 0
for d in range(3):
    for env in assignments:
        assert any(equal(0, env[0], d, y) for y in range(len(domains[d])))
        restricted_witnesses += 1

# A concrete omitted witness axiom fails in the same interpretation.
assert not any(equal(1, 0, 0, y) for y in range(len(domains[0])))

result = {
    "scope": "finite independent supplement only; uniform proof recorded separately",
    "source_sha256": hashlib.sha256(PIN.read_bytes()).hexdigest(),
    "decoded_gate": pretty(gate),
    "domain_sizes": list(map(len, domains)),
    "gate_schema_relation_cases": len(schemas),
    "gate_assignment_cases": gate_cases,
    "head3_head4_cases": heads_checked,
    "restricted_H2_cases": restricted_witnesses,
    "omitted_H2_1_0": False,
    "schemas": schemas,
}
out = ROOT / "review/zf-outgoing-star-independent.json"
out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps({k: v for k, v in result.items() if k != "schemas"}, indent=2))

