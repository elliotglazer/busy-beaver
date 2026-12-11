"""Independent readback of the entire blank-tape configurations in the note.

No imports from the constructor, window decoder or register verifier.
Require standard Python 3 with assertions enabled.
"""
from collections import deque
from pathlib import Path

N = 132
FILE = 'machine.tm'
HALT = (44, 0, 0, 'L', 132)


def read_machine():
    rows = Path(__file__).with_name(FILE).read_text('ascii').splitlines()
    table = {}
    assert len(rows) == 2 * N
    for row in rows:
        i, r, w, d, j = row.split()
        table[int(i), int(r)] = int(w), d, int(j)
    assert set(table) == {(i, b) for i in range(N) for b in range(2)}
    assert all(w in (0, 1) and d in ('L', 'R') and 0 <= j <= N
               for w, d, j in table.values())
    assert [k + v for k, v in table.items() if v[-1] == N] == [HALT]
    queue = deque([0])
    reached = {0}
    while queue:
        i = queue.popleft()
        if i < N:
            for r in range(2):
                j = table[i, r][-1]
                if j not in reached:
                    reached.add(j)
                    queue.append(j)
    print('States reachable in the transition graph (halt excluded)', len(reached - {N}), 'of', N)
    return table


def support(window, left, pad, values):
    unary = '1' * pad + '00' + ''.join('1' * (v + 1) + '0' for v in values)
    return ({left + i for i, c in enumerate(window) if c == '1'} |
            {left - 1 - i for i, c in enumerate(unary) if c == '1'})


def snapshots():
    control = format((1 << 40) - 1 - 598, '040b') + '1000101011001'
    yield 431118, 127, -10, support(control, -49, 443, [0, 0, 9, 0, 30, 0, 49])


def replay(table):
    ones = set()
    elapsed = state = x = 0
    for t, q, position, wanted in snapshots():
        while elapsed < t:
            w, d, state = table[state, int(x in ones)]
            (ones.add if w else ones.discard)(x)
            x += 1 if d == 'R' else -1
            elapsed += 1
            assert state != N
        assert state == q and x == position and ones == wanted, (elapsed, state, x, sorted(ones ^ wanted)[:10])
        print('Verified full tape at step', t, 'state', q, 'head', position, 'ones', len(ones))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    table = read_machine()
    replay(table)
    changed = table.copy()
    w, d, j = changed[0, 0]
    changed[0, 0] = (1 - w, d, j)
    try:
        replay(changed)
    except AssertionError:
        print('Rejected a changed initial write')
    else:
        raise AssertionError('Mutation reached the same checkpoints')
