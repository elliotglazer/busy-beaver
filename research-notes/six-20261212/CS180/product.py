"""Compare the two literal controllers without parsing source or emitter trees.

python -B product.py PATH_TO_NFCS181 [PATH_TO_MACHINE_TM]
"""
from collections import Counter, deque
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
OLD = "6b2980b2764d491e4adb216b6d56c2a891bbffdb2d76b7e97cdb81fb8e9b7fd4"
NEW = "26dcefa1d62cf54707080fb1d6fb7e28e45f55aa7726e6a1a0a33b7109fc9a35"


def read(path, n, digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest
    table = {}
    for line in raw.decode("ascii").splitlines():
        if not line or line.startswith("#"):
            continue
        q, b, w, d, r = line.split()
        assert (int(q), int(b)) == divmod(len(table), 2)
        assert w in ("0", "1") and d in ("L", "R") and 0 < int(r) <= n
        table[int(q), int(b)] = int(w), 1 if d == "R" else -1, int(r)
    assert len(table) == 2*n
    assert {k for k in table if table[k][2] == n} == {(0,1), (49,0)}
    return table


def boot(table, root):
    q, h = 0, 0
    tape = set()
    for _ in range(11137):
        w, d, q = table[q, int(h in tape)]
        if w:
            tape.add(h)
        else:
            tape.discard(h)
        h += d
    assert (q, h) == (root, -7)
    # PC 4 has path 0001011, with complemented address bits from the head
    # moving left. The window is the 44 address cells and the 8 guard cells.
    address = "1110100".ljust(44, "1")
    window = tuple(int(h-43+j in tape) for j in range(52))
    assert window == tuple(map(int, address[::-1]+"01111100"))
    assert h-44 not in tape and h-45 not in tape
    i = h-46
    values = [None]*9
    for register in (3,2,0,6,5,4,7,1,8):
        start = i
        while i in tape:
            i -= 1
        assert start > i
        values[register] = start-i-1
        i -= 1
    assert values == [1,0,0,0,0,0,3,4,0]
    return h, tape, window


def phase(table, root, q, h, word):
    if q == -1:
        q = root
    cells = list(word)
    for steps in range(1, 10001):
        assert 0 <= h < 52
        cells[h], d, q = table[q, cells[h]]
        h += d
        if q == root+1:
            return None, None, steps
        if h == -1:
            assert 9 <= q <= 17 or 19 <= q <= 27
            assert cells[0] == 1
            if q in (17, 27):
                assert cells[1] == 1
            return q, tuple(cells), steps
    raise AssertionError("Unfinished controller phase")


def verify(old_folder, machine):
    old = read(old_folder/"candidate.tm", 181, OLD)
    new = read(machine, 180, NEW)
    # The unbounded unary engine and extra-padding scans are byte-for-byte
    # equal as transition triples, with the same selector and return labels.
    fixed = [(q,b) for q in range(1,28) for b in range(2)] + [(28,1), (29,1)]
    for key in fixed:
        assert old[key] == new[key]
    old_seed = boot(old, 180)
    new_seed = boot(new, 179)
    assert old_seed == new_seed
    head, tape, window = old_seed
    initial = (-1, 43, window, window)
    queue = deque([initial])
    seen = {initial}
    stats = Counter()
    max_old = max_new = 0
    commands = set()
    while queue:
        q, h, left, right = queue.popleft()
        op, x, steps = phase(old, 180, q, h, left)
        op2, y, steps2 = phase(new, 179, q, h, right)
        max_old = max(max_old, steps)
        max_new = max(max_new, steps2)
        assert op == op2, (q, h, op, op2)
        if op is None:
            stats["halt"] += 1
            continue
        commands.add((op, x, y))
        stats["distinct_words" if x != y else "equal_words"] += 1
        stats["increment" if op <= 17 else "decrement"] += 1
        for scanner in ((28,) if op <= 17 else (28, 29)):
            nxt = scanner, 0, x, y
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return dict(status="PASS", old_sha256=OLD, new_sha256=NEW,
                boot_steps=11137, boot_head=head, boot_ones=len(tape),
                engine_rows=len(fixed), paired_entries=len(seen),
                paired_issues=len(commands), outcomes=dict(stats),
                max_steps_181=max_old, max_steps_180=max_new)


if __name__ == "__main__":
    path = Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).with_name("machine.tm")
    print(json.dumps(verify(Path(sys.argv[1]), path), sort_keys=True))
