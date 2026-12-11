"""Independent readback of the entire blank-tape configurations in the note.

No imports from the constructor, window decoder or register verifier.
Require standard Python 3 with assertions enabled.
"""
from collections import deque
from pathlib import Path

N = 159
FILE = 'machine.txt'
HALT = (101, 0, 0, 'R', 159)


def read_machine():
    rows = Path(__file__).with_name(FILE).read_text('ascii').splitlines()
    table = {}
    assert len(rows) == N
    for i, row in enumerate(rows):
        cells = row.split()
        assert len(cells) == 2
        for r, token in enumerate(cells):
            if token == '---':
                assert (i, r) == HALT[:2]
                token = '0R159'
            table[i, r] = int(token[0]), token[1], int(token[2:])
    assert set(table) == {(i, b) for i in range(N) for b in range(2)}
    assert all(w in (0, 1) and d in ('L', 'R') and 0 <= j <= N
               for w, d, j in table.values())
    assert [k + v for k, v in table.items() if v[-1] == N] == [HALT]
    complete = Path(__file__).with_name('machine.tm').read_text('ascii').splitlines()
    assert complete == [f"{i} {r} {w} {d} {j}" for (i,r),(w,d,j) in sorted(table.items())]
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
    control = format(0x7e7fffffffff, '048b')[::-1]
    for t, pad, values in [(11960, 19, [9, 0, 3, 0, 0, 0, 0, 0]),
                           (31584, 74, [3, 0, 0, 0, 0, 0, 0, 0]),
                           (42726, 91, [0, 0, 0, 0, 0, 0, 2, 0])]:
        yield t, 88, -8, support(control, -47, pad, values)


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
