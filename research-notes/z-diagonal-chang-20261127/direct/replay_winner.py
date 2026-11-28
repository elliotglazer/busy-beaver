"""Replay the released direct machines using their saved maps and actual exported rows."""
import hashlib
import json
from pathlib import Path
from build import build, replay, blank, halt
from covered import live_arms
from price import clean, assemble, symbolic
from frozen_formula import formula
from check_formula import run as check_formula

BASE = Path(__file__).resolve().parent / "best"


def read_table(data, size):
    rows = {}
    for line in data.decode("ascii").splitlines():
        q, bit, write, move, target = line.split()
        q, bit, write, target = map(int, (q, bit, write, target))
        assert move in ("L", "R") and write in (0, 1) and 0 <= target <= size
        assert (q, bit) not in rows
        rows[q, bit] = write, 1 if move == "R" else -1, target
    assert set(rows) == {(q, bit) for q in range(size) for bit in (0, 1)}
    return rows


def squares(raw, final, projection, covered):
    for (state, bit) in covered:
        write, move, target = raw[state, bit]
        assert final[projection[state], bit] == (write, move, projection[target])


def startup(rows, steps):
    state = head = 0
    tape = set()
    for _ in range(steps):
        write, move, state = rows[state, int(head in tape)]
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += move
    return state, head, tape


def verify(mode):
    metadata = json.loads((BASE / (mode + ".json")).read_bytes())
    program_file = BASE / (mode + "-program.json")
    program = json.loads(program_file.read_bytes())
    schema = check_formula(program_file)
    term = clean(formula(mode, True))
    assert json.loads(json.dumps(term)) == program["ast"]
    word = assemble(term)
    assert word == program["word"] and len(word) == metadata["program_operations"]
    symbolic(word, term)
    raw, expected = build(word, metadata["layout"])
    count, arms = replay(raw, expected)
    steps = blank(raw)
    assert (len(expected), count, steps) == (metadata["source_sites"], metadata["checked_windows"], metadata["startup_steps"])
    covered = live_arms(raw, arms, steps)
    certificate = json.loads((BASE / (mode + "-map.json")).read_bytes())
    saved = {tuple(row) for row in certificate["rows"]}
    assert saved == covered and len(saved) == metadata["covered_rows"] and (0, 0) in saved
    projection = {int(k): v for k, v in certificate["projection"].items()}
    size = metadata["states"]
    assert projection[0] == 0 and projection[halt] == size
    assert {k for k, v in projection.items() if v == size} == {halt}
    assert set(projection.values()) == set(range(size + 1))
    data = (BASE / (mode + ".tm")).read_bytes()
    assert hashlib.sha256(data).hexdigest() == metadata["sha256"]
    final = read_table(data, size)
    squares(raw, final, projection, saved)
    s, head, tape = startup(raw, steps)
    assert s == 157 and head == -121 and len(tape) == 186
    assert startup(final, steps) == (projection[s], head, tape)
    damaged = dict(final)
    w, m, t = damaged[0, 0]
    damaged[0, 0] = 1 - w, m, t
    try:
        squares(raw, damaged, projection, saved)
    except AssertionError:
        pass
    else:
        raise AssertionError("changed startup write passed projection")
    assert saved - {(0, 0)} != covered
    return dict(mode=mode, states=size, covered_rows=len(saved), physical_windows=count,
                startup_steps=steps, same_blank_configuration=True, rejected_changed_write=True,
                detects_missing_startup_row=True, formula=schema, sha256=metadata["sha256"])


if __name__ == "__main__":
    for mode in ("power", "diagonal-seed", "diagonal-fallback"):
        print(json.dumps(verify(mode)), flush=True)
