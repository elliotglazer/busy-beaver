"""Generate the register program for the 275-state I3 machine.

Program conventions follow James Chang's I3_276/Search/Program.lean.
"""
# Physical slot numbers, in source register order.
np, pl, goal, fr, guess, lv, dc, u, tmp, tok, expct = 0, 8, 3, 6, 9, 4, 2, 7, 5, 10, 1
# Physical (arity, tag) after the two transpositions of Calculus/Relabel.lean.
SYMBOLS = dict(J=(0, 0), D=(0, 1), E=(0, 2), K=(0, 3), I=(0, 4),
               C=(1, 0), n=(1, 3), v=(1, 4), N=(2, 3), p=(2, 4))


def words(revised):
    # Prefix notation. C choice, n complement, v converse, N NAND, p product.
    # a,b,c ordinary captures, d guarded capture, r exchange.
    U = 'NnEE'
    P = 'npvEnE'
    S = 'pvC' + P + 'C' + P

    def meet(*xs):
        return xs[0] if len(xs) == 1 else 'nN' + xs[0] + meet(*xs[1:])

    F = meet('Ca', 'a')
    X = 'pvE' + F
    B1 = 'p' + meet('npn' + X + 'E', 'npvEp' + F + 'nE') + U
    B2 = 'Npva' + meet('npab', 'c') + 'b'
    B3 = 'NpvJpdJnd' if revised else 'NpdJpJnd'
    B4 = 'Nanp' + F + U
    B5 = 'NpvCaCanI'
    B6 = 'Nv' + P + meet(P, 'nI')
    equations = [
        ('Nvavb', 'vNab', 1),
        ('paI', 'a', 0),
        ('papbc', 'ppabc', 2),
        ('p' + P + 'p' + S + 'pE' + S, 'pE' + S, 0),
        (meet(B1, B2, B3, B4, B5, B6), U, 0),
        (meet('I', 'pJ' + U), 'D', 0),
        (meet('I', 'pKp' + S + U), 'D', 0),
        ('a', meet('nnNnab', 'a'), 0),
        (meet('b', 'c', 'a'), meet('nnNnab', 'c', 'b'), 0),
        ('K', 'pED', 0)]
    result = []
    for lhs, rhs, omit in equations:
        for side in (lhs, rhs):
            pending = 1
            for x in side:
                assert pending > 0 and (x in SYMBOLS or x in 'abcd')
                pending += SYMBOLS.get(x, (0, 0))[0] - 1
            assert pending == 0
        if omit:
            assert lhs[-omit:] == rhs[-omit:]
            lhs, rhs = lhs[:-omit], rhs[:-omit]
        result.append(lhs + 'r' + rhs)
    return result


def inc(r):
    return [('+', r)]


def branch(r, pos, zero):
    return [('?', r, pos, zero)]


def loop(r, body, post=False):
    return [('*', r, body, post)]


def clear(r):
    return loop(r, [])


def move(r, s):
    return loop(r, inc(s))


def unpair(a, b, src):
    return loop(src, inc(b) + branch(a, [], move(b, a)))


def copy(src, dst):
    return loop(src, inc(dst) + inc(u)) + move(u, src)


def pop(src, dst):
    return unpair(dst, u, src) + move(u, src)


def read(dst):
    return pop(pl, tok) + move(tok, dst)


compare = (loop(tok, branch(expct, [], clear(guess))) +
           branch(expct, clear(expct) + clear(guess), []))
eat = pop(fr, tok) + compare
exchange = move(fr, u) + move(lv, fr) + move(u, lv)


def part(left):
    return (unpair(expct, u, tmp) + move(expct if left else u, tmp) +
            clear(u if left else expct))


def emit(x):
    if x == 'r':
        return exchange
    if x in SYMBOLS:
        arity, tag = SYMBOLS[x]
        return inc(expct)*(arity+1) + eat + inc(expct)*tag + eat
    body = (pop(tmp, expct) + copy(expct, goal) + inc(expct) + eat +
            pop(tmp, expct) + inc(expct)*(3 if x == 'd' else 0) + eat)
    scan = loop(goal, body, post=True)
    if x == 'c':
        return scan
    route = {'a': part(False), 'b': part(True) + part(False), 'd': []}
    return clear(goal) + clear(tmp) + copy(dc, tmp) + route[x] + scan


def trie(paths):
    if paths == ['']:
        return []
    groups = {}
    for path in paths:
        groups.setdefault(path[0], []).append(path[1:])
    arms = [emit(x) + trie(tails) for x, tails in groups.items()]
    if len(arms) == 1:
        return arms[0]
    suffix = list(groups) == ['I', 'p']
    dispatch = arms[-1]
    for arm in reversed(arms[:-1]):
        dispatch = branch(tmp if suffix else goal, dispatch, arm)
    return dispatch if suffix else read(goal) + dispatch


def source(revised):
    restart = copy(np, pl) + inc(np) + clear(fr) + inc(fr)*4
    produce = pop(pl, tok) + loop(tok, inc(guess) + inc(lv))
    field = pop(lv, expct) + eat
    output = clear(goal) + move(fr, expct) + move(lv, tok) + compare + clear(dc)
    finish = branch(guess, branch(guess, inc(fr)*2 + move(guess, fr) +
                                  [('entry',)], [('halt',)]), [('entry',)])
    return {
        'entry': branch(pl, [], restart) + produce + read(goal) + [('context',)],
        'context': branch(goal, branch(goal, field*2 + [('context',)],
                                      exchange + [('rows',)]), [('rows',)]),
        'rows': read(dc) + trie(words(revised)) + output + finish}


def compile_source(revised):
    g = {}

    def build(code, end=None):
        for instr in reversed(code):
            kind, *args = instr
            if kind in ('entry', 'context', 'rows'):
                end = kind
                continue
            i = len(g)
            g[i] = None  # reserve the loop head before building its body
            if kind == '+':
                g[i] = (kind, args[0]), (end,)
            elif kind == '?':
                r, pos, zero = args
                g[i] = ('-', r), (build(zero, end), build(pos, end))
            elif kind == '*':
                r, body, post = args
                first = build(body, i)
                g[i] = ('-', r), (end, first)
                if post:
                    end = first
                    continue
            else:
                assert kind == 'halt'
                g[i] = 'halt', ()
            end = i
        return end

    labels = {label: build(code) for label, code in source(revised).items()}
    for i, (op, succ) in g.items():
        g[i] = op, tuple(labels.get(j, j) for j in succ)
    return labels['entry'], g


def check(g, root, revised):
    source_root, source_graph = compile_source(revised)
    jumps = set()

    def follow(a):
        local = set()
        while g[a][0] == 'jump':
            assert a not in local
            local.add(a)
            a, = g[a][1]
        jumps.update(local)
        return a

    # Several occurrences of a common continuation may use one address.
    # The graph of this map is a bisimulation, with the order of exits fixed.
    forward = {}
    pending = [(source_root, follow(root))]
    for i, a in pending:
        if i in forward:
            assert forward[i] == a
            continue
        forward[i] = a
        op, succ = source_graph[i]
        decoded, dest = g[a]
        assert (op, len(succ)) == (decoded, len(dest)), (i, a, op, decoded)
        pending.extend((j, follow(b)) for j, b in zip(succ, dest))
    assert set(forward) == set(source_graph)
    image = set(forward.values())
    assert image | jumps == set(g)
    print('Source graph matched:', len(forward), 'source instructions,',
          len(image), 'nonjump sites,', len(jumps), 'jump sites.')
