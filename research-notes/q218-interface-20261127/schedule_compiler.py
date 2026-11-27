"""Compile a supplied finite Horn object/proof DAG to an exact last-use schedule."""
from live_interface import EMPTY, RULES, bits, replay, step
from object_chart import ARITY, TAGS, Objects, check_proof


def inspect(objects, pattern, fact):
    """The object slots this fixed pattern must inspect, including opaque leaf variables."""
    if pattern[0] != fact[0] or len(pattern) != len(fact):
        raise ValueError("judgment mismatch")
    needed = set()
    todo = list(zip(pattern[1:], fact[1:]))
    while todo:
        p, i = todo.pop()
        needed.add(i)
        if not isinstance(p, str):
            record = objects[i]
            if record[0] != p[0]:
                raise ValueError("constructor mismatch")
            todo.extend(zip(p[1:], record[1:]))
    return needed


def schedule_graph(domain, rows, require_terminal=True):
    nodes = domain.nodes
    for i, (tag, *children) in enumerate(nodes):
        if tag not in TAGS or len(children) != ARITY[tag] or any(not 0 <= j < i for j in children):
            raise ValueError("invalid acyclic object table")
    if not rows or not check_proof(domain, rows, rows[-1][1]):
        raise ValueError("invalid ground certificate")
    if require_terminal and rows[-1][1] != ("Th", domain.ids[("F",)]):
        raise ValueError("terminal False required")
    used = {len(rows) - 1}
    for i in reversed(range(len(rows))):
        if i in used:
            used.update(rows[i][2])
    rank = []
    for _, *children in nodes:
        r = sorted((rank[j] for j in children), reverse=True)
        rank.append(1 if not r else r[0] + (len(r) == 2 and r[0] == r[1]))

    # Plan allocations before their first row, prioritizing the higher-rank child.
    events, created, accessed = [], set(), {}
    def request(root):
        stack = [(root, False)]
        while stack:
            j, finish = stack.pop()
            if j in created:
                continue
            if finish:
                created.add(j)
                events.append(("new", j))
            else:
                stack.append((j, True))
                for k in sorted(nodes[j][1:], key=lambda c:rank[c]):
                    if k not in created:
                        stack.append((k, False))
    for i in sorted(used):
        rid, head, refs = rows[i]
        _, pat, body = RULES[rid]
        touched = inspect(nodes, pat, head)
        for p, j in zip(body, refs):
            touched.update(inspect(nodes, p, rows[j][1]))
        accessed[i] = touched
        for root in head[1:]:
            request(root)
        for obj_id in sorted(touched):
            request(obj_id)
        events.append(("prove", i))

    last_o, last_f = {}, {}
    for e, (kind, i) in enumerate(events):
        if kind == "new":
            for j in (i, *nodes[i][1:]):
                last_o[j] = e
        else:
            for j in accessed[i]:
                last_o[j] = e
            for j in (i, *rows[i][2]):
                last_f[j] = e

    active_o, active_f, path, state = [], [], [], EMPTY
    peak = bits(state)
    def emit(action):
        nonlocal state, peak
        state = step(state, action)
        if state is None:
            raise AssertionError(("schedule failed", action))
        peak = max(peak, bits(state))
        path.append(action)
    for e, (kind, i) in enumerate(events):
        if kind == "new":
            tag, *children = nodes[i]
            emit(("new", tag, *(active_o.index(j) for j in children)))
            active_o.append(i)
        else:
            rid, fact, refs = rows[i]
            emit(("derive", rid, tuple(active_o.index(j) for j in fact[1:]),
                  tuple(active_f.index(j) for j in refs)))
            active_f.append(i)
        if e + 1 == len(events):
            break
        for j in reversed(range(len(active_f))):
            if last_f[active_f[j]] == e:
                emit(("drop_fact", j))
                active_f.pop(j)
        for j in reversed(range(len(active_o))):
            if last_o[active_o[j]] == e:
                emit(("drop_obj", j))
                active_o.pop(j)
    _, rebuilt, _ = replay(path)
    assert [r for r, _, _ in rebuilt] == [rows[i][0] for i in sorted(used)]
    return path, peak


def ordinary_fixture(rows):
    """Bounded convenience adapter to the archived ordinary-G translator."""
    from horn_translate import compile_rows
    cert = compile_rows(rows)
    domain = Objects()
    def add(root):
        stack, out = [(root, False)], []
        while stack:
            item, finish = stack.pop()
            if not finish:
                stack.append((item, True))
                stack.extend((c, False) for c in reversed(item[1:]))
                continue
            arity = len(item) - 1
            children = out[-arity:] if arity else []
            if arity:
                del out[-arity:]
            out.append(domain.intern((item[0], *children)))
        return out[0]
    ground = [(rid, (fact[0], *(add(a) for a in fact[1:])), tuple(refs)) for rid, fact, refs in cert]
    return domain, ground
