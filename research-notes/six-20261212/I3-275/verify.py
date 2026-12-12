"""Check the 275-state I3 table and its source program. Python 3.9+, no packages.

By default recover the pinned predecessor from the new table and check its digest.
An optional argument supplies the predecessor directly. With that argument and
--write, produce the neighboring machine.tm again before checking it.
"""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError('verification requires Python assertions (omit -O)')

PREDECESSOR = 'fcf17b455fb6519203d210b02cb38a99b662dcdf73b73e59be767e503133b663'
MACHINE = Path(__file__).resolve().with_name('machine.tm')
# Keys and targets here use the old labels. Directions are +1 right, -1 left.
CHANGES = {(246, 1): (200, 241), (250, 0): (254, 258),
           (250, 1): (255, 159), (261, 1): (150, 255)}
REMOVED = {(254, 0): (0, 1, 258), (254, 1): (1, 1, 159)}
INC = (56, 22, 36, 51, 63, 19, 31, 45, 42, 57, 34)
DEC = (28, 43, 10, 14, 25, 23, 37, 52, 18, 30, 44)
GUARD = b'01111101'  # include a blank at the left


def serialize(t):
    rows = ['#! start 0']
    for (q, b), (w, step, r) in sorted(t.items()):
        d = {1: 'R', -1: 'L'}[step]
        rows.append(f'{q} {b} {w} {d} {r}')
    return ('\n'.join(rows)+'\n').encode('ascii')


def parse(raw, n):
    result = {}
    for row in raw.decode('ascii').splitlines()[1:]:
        q, b, w, direction, r = row.split()
        result[int(q), int(b)] = int(w), {'L': -1, 'R': 1}[direction], int(r)
    assert serialize(result) == raw
    assert set(result) == {(q, b) for q in range(n) for b in (0, 1)}
    assert all(w in (0, 1) and 0 <= r <= n for w, _, r in result.values())
    assert {k: v for k, v in result.items() if v[2] == n} == {(107, 0): (0, 1, n)}
    return result


def rename(t, f):
    return {(f(q), b): (w, step, f(r)) for (q, b), (w, step, r) in t.items()}


def reach(t, start, ends):
    seen = set(start)
    pending = list(seen)
    for q in pending:
        for b in (0, 1):
            r = t[q, b][2]
            if r not in ends and r not in seen:
                pending.append(r)
                seen.add(r)
    return seen


def tables():
    opt = argparse.ArgumentParser(description=__doc__)
    opt.add_argument('original', nargs='?', type=Path)
    opt.add_argument('--write', action='store_true')
    args = opt.parse_args()
    if args.original:
        raw = args.original.read_bytes()
    else:
        assert not args.write, '--write needs the predecessor file'
        recovered = rename(parse(MACHINE.read_bytes(), 275), lambda q: q + (q >= 254))
        recovered.update(REMOVED)
        for (q, b), (r, _) in CHANGES.items():
            recovered[q, b] = b, 1, r
        raw = serialize(recovered)
    assert sha256(raw).hexdigest() == PREDECESSOR
    old = parse(raw, 276)
    t = old.copy()
    for (q, b), (r, s) in CHANGES.items():
        assert t[q, b] == (b, 1, r)
        t[q, b] = b, 1, s
    assert reach(t, [0], {276}) == set(range(276)) - {254}
    for k, row in REMOVED.items():
        assert t.pop(k) == row
    assert all(r != 254 for _, _, r in t.values())
    new = rename(t, lambda q: q - (q > 254))
    if args.write:
        MACHINE.write_bytes(serialize(new))
    data = MACHINE.read_bytes()
    assert parse(data, 275) == new
    print('machine.tm', len(data), 'bytes', sha256(data).hexdigest())
    return old, new


def startup(t):
    ones = set()
    q = h = 0
    for _ in range(106890):
        assert q not in (246, 250, 261)
        w, step, q = t[q, int(h in ones)]
        (ones.add if w else ones.discard)(h)
        h += step
    assert (q, h) == (78, 8)
    word = '01111101' + '1' * 198 + '0' + '01' * 11
    assert ones == {i for i, bit in enumerate(word) if bit == '1'}


def unary_kernel(old, new):
    # Check the whole control closure up to the two return scans.
    kernel = reach(old, INC + DEC, {71, 83})
    assert len(kernel) == 31
    for q in kernel | {71, 83}:
        for b in (0, 1):
            assert old[q, b] == new[q, b]
    for q in INC + DEC:
        assert new[q, 1] == (1, 1, q)
    for q in (71, 83):
        assert new[q, 1] == (1, -1, q)


def local(t, n, addr):
    """All traces are literal within the eight left cells and 64-bit header."""
    left = len(GUARD)
    base = bytearray(c - 48 for c in GUARD + addr)
    assert len(base) == left + 64

    def trace(a, q, x):
        for _ in range(350):
            assert 0 <= x < len(a)
            w, step, q = t[q, a[x]]
            a[x] = w
            x += step
            if q == n:
                return q
            if q == 78:
                assert x == left and a[:left] == base[:left]
                return q
            if x == len(a):
                assert q in INC + DEC
                return q
        raise AssertionError('header trace too long')

    def header(a):
        return bytes(bit + 48 for bit in a[left:])

    a = base.copy()
    q = trace(a, 78, left)
    if q == n:
        return 'halt', ()
    if q == 78:
        return 'jump', (header(a),)
    targets = []
    for ret in ((71, 83) if q in DEC else (83,)):
        b = a.copy()
        assert trace(b, ret, len(b)-1) == 78
        targets.append(header(b))
    op = ('-', DEC.index(q)) if q in DEC else ('+', INC.index(q))
    return op, tuple(targets)


ROOT = b'1'*64


def decode(t, n):
    g = {}
    seen = {ROOT}
    queue = [ROOT]
    for a in queue:
        op, succ = local(t, n, a)
        g[a] = op, succ
        for b in succ:
            if b not in seen:
                seen.add(b)
                queue.append(b)
        assert len(queue) <= 11172
    count = Counter(op[0] for op, _ in g.values())
    assert count == {'+': 3000 if n == 276 else 3012,
                     '-': 5434 if n == 276 else 5454,
                     'j': 2695 if n == 276 else 2705, 'h': 1}, count
    print(n, 'states,', len(g), 'header sites,', dict(count))
    return g



if __name__ == '__main__':
    import program
    old, new = tables()
    startup(old)
    startup(new)
    unary_kernel(old, new)
    print('Checked both blank runs through step 106890 and the 31-state unary kernel.')
    program.check(decode(old, 276), ROOT, revised=False)
    program.check(decode(new, 275), ROOT, revised=True)
