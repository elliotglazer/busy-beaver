"""Regenerate the table from the pinned PA141 donor and a transition patch.

Use --write to write the two local outputs. By default check both.
"""
from collections import deque
from hashlib import sha256
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
PINS = {
    "machine141.tm": "36bbf32dcec2126cd398d9561b9457bd2b8a376573998975f1cc0f4bab58e29a",
    "formula141.txt": "febcae81a36d909d63e753abb833f40c3a9a6f7022b022d1d1a514723dc7ae0f",
    "arithmetic.py": "e64e3c41ddec9d3c85babf8cf061b9dd721da0cbaf636dbc714bf2d5c514be31",
}

if not __debug__:
    raise RuntimeError("Use Python without -O.")


def donor(path=None):
    if path:
        return Path(path)
    for p in (HERE.parent, HERE.parent / "inputs", HERE.parent.parent, HERE.parent.parent / "inputs", HERE.parents[3]):
        if (p / "pa141-20261210" / "arithmetic.py").is_file():
            return p / "pa141-20261210"
    raise FileNotFoundError("Pass the PA141 directory using --donor DIR.")


def read_source(path, name):
    data = (donor(path) / name).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == PINS[name], name
    return data


def parse(raw, states):
    rows = {}
    for line in raw.decode("ascii").splitlines():
        state, bit, symbol, direction, dest = line.split()
        key = int(state), int(bit)
        assert key not in rows
        assert direction in ("L", "R") and symbol in ("0", "1")
        assert 0 <= int(dest) <= states
        rows[key] = (int(symbol), -1 if direction == "L" else 1, int(dest))
    assert set(rows) == {(q, b) for q in range(states) for b in range(2)}
    return rows


def build(path=None, write=False):
    patch = json.loads((HERE / "patch.json").read_text("ascii"))
    rows = parse(read_source(path, "machine141.tm"), 141)
    word = read_source(path, "formula141.txt").decode("ascii").strip()
    i, j, replacement = patch["splice"]
    word = word[:i] + replacement + word[j:]
    edits = {}
    for q, b, w, d, to in patch["transitions"]:
        assert q != 141 and b in (0, 1) and (q, b) not in edits
        assert w in (0, 1) and d in (-1, 1)
        edits[q, b] = w, d, to
    rows.update(edits)

    waiting = deque([0])
    used = set()
    while waiting:
        q = waiting.popleft()
        if q in used or q == 141:
            continue
        used.add(q)
        for b in range(2):
            waiting.append(rows[q, b][2])
    assert sorted(set(range(141)) - used) == patch["pruned"]
    assert all(q in used for q, b in edits)
    n = len(used)
    assert n == patch["states"]
    index = {q: i for i, q in enumerate(sorted(used))}
    index[141] = n
    body = []
    for old in sorted(used):
        for b in range(2):
            w, d, to = rows[old, b]
            body.append(f"{index[old]} {b} {w} {'R' if d == 1 else 'L'} {index[to]}\n")
    machine = "".join(body).encode("ascii")
    assert sha256(machine).hexdigest() == patch["sha256"]
    outputs = {"machine.tm": machine, "formula.txt": (word + "\n").encode("ascii")}
    for name, raw in outputs.items():
        if write:
            (HERE / name).write_bytes(raw)
        assert (HERE / name).read_bytes().replace(b"\r\n", b"\n") == raw
    return n, machine, word


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--donor")
    args = parser.parse_args()
    n, table, word = build(args.donor, args.write)
    print(n, "states,", len(word), "symbols,", sha256(table).hexdigest())
