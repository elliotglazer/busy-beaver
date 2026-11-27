"""Convert an archived skeleton solution into one raw-chart object fragment."""
from object_chart import ARITY, JUDGMENTS, RULES, TAGS, Closure, Objects, check_proof, encode_fragment
from skeleton import BadSkeleton, Equations
from horn import F, Th


def check_coarse_signature():
    for _, head, body in RULES:
        for atom in (head, *body):
            assert atom[0] in JUDGMENTS and len(atom) == ARITY[atom[0]] + 1
            pending = list(atom[1:])
            while pending:
                obj = pending.pop()
                if isinstance(obj, str):
                    continue
                assert obj[0] in TAGS and len(obj) == ARITY[obj[0]] + 1
                pending.extend(obj[1:])


def solution_fragment(skeleton, terminal=True):
    if not skeleton:
        raise BadSkeleton("empty")
    eq = Equations()
    roots = []
    for i, (rid, refs) in enumerate(skeleton):
        if not 0 <= rid < len(RULES) or any(not 0 <= j < i for j in refs):
            raise BadSkeleton("bad rule or reference")
        _, head, body = RULES[rid]
        if len(body) != len(refs):
            raise BadSkeleton("wrong premise count")
        scope = {}
        roots.append(eq.pattern(head, scope))
        for atom, ref in zip(body, refs):
            eq.pending.append((eq.pattern(atom, scope), roots[ref]))
    if terminal:
        eq.pending.append((roots[-1], eq.pattern(Th(F), {})))
    eq.solve()

    domain = Objects()
    object_ids = {}
    pending = {j for j in range(len(eq.parent)) if eq.find(j) == j}
    judgments = {}
    while pending:
        ready = []
        for j in sorted(pending):
            tag, old_children = eq.shape[j] or ("O", ())
            children = [eq.find(i) for i in old_children]
            if not all(i in object_ids for i in children):
                continue
            node = (tag, *(object_ids[i] for i in children))
            if tag in JUDGMENTS:
                judgments[j] = node
            else:
                assert tag in TAGS
                object_ids[j] = domain.intern(node)
            ready.append(j)
        if not ready:
            raise BadSkeleton("cyclic or wrong-sort solution")
        pending.difference_update(ready)
    facts = [judgments[eq.find(j)] for j in roots]
    rows = [(rid, fact, refs) for (rid, refs), fact in zip(skeleton, facts)]
    assert check_proof(domain, rows, facts[-1])
    return encode_fragment(domain.nodes), facts[-1]


def check():
    from object_chart_checks import find, merged, obj, q, tree_word
    from object_phase import compare_erased
    check_coarse_signature()
    a, b, c = q.EQ_AXIOMS[0], q.Q_AXIOMS[0], q.Q_AXIOMS[1]
    p = q.Imp(b, a)
    goal = obj(q.Imp(c, p))
    original, chart = merged([tree_word(obj(q.Imp(a, p))), tree_word(obj(q.Imp(p, q.Imp(c, p))))])
    before = chart.proof(("Th", find(original, goal)))
    skeleton = [(rid, refs) for rid, _, refs in before]
    word, end = solution_fragment(skeleton, terminal=False)
    domain, rerun = merged([word])
    after = rerun.proof(end)
    assert after and check_proof(domain, after, end)
    assert compare_erased(after, False, 10_000_000)[0]
    assert not compare_erased(after, True, 10_000_000)[0]
    try:
        solution_fragment(skeleton, terminal=True)
    except BadSkeleton:
        pass
    else:
        raise AssertionError("the nonterminal theorem passed the False requirement")
    print(f"{len(RULES)} coarse signatures checked; {len(skeleton)} erased rows rebuilt into "
          f"one {len(domain.nodes)}-object fragment and {len(after)} certified chart rows")


if __name__ == "__main__":
    check()
