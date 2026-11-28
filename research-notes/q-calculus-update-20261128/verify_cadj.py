"""Reassemble both CADJ tables and check their decoder windows and startup."""
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "z-native-k-20261128"))
from context import E, I, M, N, Q, W, assemble, blank, bundle, eqv, ex, fold
from context import live_arms, parts, replay, simplify, symbolic
from multicut import emit
from replay_winner import read_table, squares, startup


def verify(stem):
    receipt = json.loads((HERE / (stem + ".json")).read_text())
    x, y, z, t = receipt["labels"]
    eq_vac, mem_vac, symmetry, _ = parts("plain")
    member = M(t, z)
    old = M(t, x)
    if stem == "cadj216":
        assert receipt["k"] == 0
        matrix = eqv(I(old, E(t, y)), member)
        law = ex(z, Q(t, matrix))
        term = simplify(N(I(eq_vac, I(mem_vac, N(W(symmetry, law))))))
    else:
        assert stem == "swapped216" and receipt["k"] == 1
        matrix = eqv(member, I(old, E(y, t)))
        law = ex(z, Q(t, matrix))
        swapped = I(E("H", "D"), Q("A", E("D", "H")))
        term = simplify(bundle([swapped, mem_vac, law]))
    word = assemble(term)
    symbolic(word, term)
    raw, expected = emit(word, receipt["cut"], receipt["seed"])
    cases, arms = replay(raw, expected)
    boot = blank(raw)
    mask = live_arms(raw, arms, boot)
    table, projection = fold(raw, mask, receipt["fold"])
    assert table == (HERE / (stem + ".tm")).read_bytes()
    assert hashlib.sha256(table).hexdigest() == receipt["sha"]
    final = read_table(table, receipt["count"])
    squares(raw, final, projection, mask)
    head, position, tape = startup(raw, boot)
    assert startup(final, boot) == (projection[head], position, tape)
    assert (cases, len(expected), boot) == (receipt["cases"], receipt["sites"], receipt["boot"])
    print(stem, len(word), "operations,", cases, "windows,", boot, "startup steps")


if __name__ == "__main__":
    verify("cadj216")
    verify("swapped216")
