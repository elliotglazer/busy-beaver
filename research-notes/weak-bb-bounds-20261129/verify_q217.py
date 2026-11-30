"""Construct Q217 from the frozen historical Q218 and check the map on head windows."""
from collections import deque
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "machines/q218/machine.tm"
SOURCE_SHA = "d147363c8afd6bcc352777c1ed3a76bfc2f02826120215e9a3c4d5311164302b"


def read_table(raw):
    table = {}
    for line in raw.decode("ascii").splitlines():
        q, b, w, move, dest = line.split()
        key = int(q), int(b)
        assert key not in table and move in {"R", "L"} and w in {"1", "0"}
        table[key] = int(w), move, int(dest)
    n = len(table) // 2
    assert set(table) == {(q, b) for q in range(n) for b in (0, 1)}
    assert all(0 <= dest <= n for _, _, dest in table.values())
    return table, n


def project(q):
    if q == 213:
        return 206
    return q - int(q > 213)


def build(old):
    rows = []
    for (q, bit), (write, move, dest) in sorted(old.items()):
        if q != 213:
            rows.append(f"{project(q)} {bit} {write} {move} {project(dest)}\n")
    return "".join(rows).encode("ascii")


def audit_windows(old, new, n):
    # Triple (left, scanned, right). Each newly exposed cell gets both choices.
    todo = deque([(0, (0, 0, 0))])
    seen = set(todo)
    covered = set()
    while todo:
        q, (left, bit, right) = todo.popleft()
        covered.add((q, bit))
        write, move, dest = old[q, bit]
        assert new[project(q), bit] == (write, move, project(dest))
        if dest == n:
            continue
        for outer in (0, 1):
            window = (outer, left, write) if move == "L" else (write, right, outer)
            item = dest, window
            if item not in seen:
                seen.add(item)
                todo.append(item)
    assert set(old) - covered == {(213, 0)}
    return len(seen), len(covered)


def main():
    raw = SOURCE.read_bytes()
    assert sha256(raw).hexdigest() == SOURCE_SHA
    old, n = read_table(raw)
    assert n == 218
    assert {k for k, row in old.items() if row[2] == 213} == {(216, 0)}
    assert {k for k, row in old.items() if row[2] == 216} == {(199, 1)}
    assert old[199, 1] == (1, "L", 216) and old[216, 0] == (0, "R", 213)
    assert old[213, 1] == old[206, 1]
    out = HERE / "q217.tm"
    expected = build(old)
    if sys.argv[1:] == ["--build"]:
        out.write_bytes(expected)
    assert out.read_bytes() == expected
    new, m = read_table(out.read_bytes())
    assert m == 217 and project(n) == m and project(0) == 0
    windows, arms = audit_windows(old, new, n)
    print(f"{m} states, {2*m} rows, {windows} head windows, {arms} covered source rows")
    print(f"SHA-256 {sha256(expected).hexdigest()}")


if __name__ == "__main__":
    main()
