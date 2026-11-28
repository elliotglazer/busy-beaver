"""Rebuild the two comparison tables from the recorded compiler choices."""

import hashlib
import json
import runpy
from pathlib import Path


HERE = Path(__file__).resolve().parent


def verify_cadj():
    receipt = json.loads((HERE / "cadj223.json").read_text())
    tools = runpy.run_path(str(HERE / "price199.py"))
    from context import E, I, M, N, Q, W, eqv, ex, parts, simplify

    x, y, z, t = receipt["labels"]
    eq_vac, mem_vac, symmetry, _ = parts("plain")
    matrix = eqv(I(M(t, x), E(t, y)), M(t, z))
    law = ex(z, Q(t, matrix))
    formula = simplify(N(I(eq_vac, I(mem_vac, N(W(symmetry, law))))))
    word = tools["assemble"](formula)
    assert list(word) == receipt["word"]
    tools["symbolic"](word, formula)
    raw, boundaries = tools["emit"](word, receipt["cut"], receipt["seed"])
    count, _, table, _, checks = tools["checked"](raw, boundaries, [receipt["fold"]])
    assert count == receipt["count"] == 223
    assert table == (HERE / "cadj223.tm").read_bytes()
    assert (checks["domains"], checks["sites"], checks["boot"]) == (
        receipt["cases"], receipt["sites"], receipt["boot"]
    )
    print("cadj223", count, "states,", checks["domains"], "windows,", checks["boot"], "startup steps")


def verify(stem, builder):
    receipt = json.loads((HERE / (stem + ".json")).read_text())
    tools = runpy.run_path(str(HERE / builder))
    if stem == "gate233":
        formula = tools["formula"](receipt["labels"], receipt["reverse"])
        cuts = [receipt["cut"]]
        fold_seed = receipt["fold_seed"]
        state_count = receipt["states"]
    else:
        formula = tools["source"](receipt["mode"])
        cuts = receipt["cuts"]
        fold_seed = receipt["fold"]
        state_count = receipt["count"]
    word = tools["assemble"](formula)
    tools["symbolic"](word, formula)
    raw, boundaries = tools["emit"](word, cuts, receipt["seed"])
    count, _, table, _, checks = tools["checked"](raw, boundaries, [fold_seed])
    assert count == state_count
    assert checks["domains"] == receipt["windows"]
    assert checks["sites"] == receipt["sites"]
    assert checks["boot"] == receipt["startup"]
    assert table == (HERE / (stem + ".tm")).read_bytes()
    assert hashlib.sha256(table).hexdigest() == receipt["sha256"]
    print(stem, count, "states,", checks["domains"], "windows,", checks["boot"], "startup steps")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification assertions.")
    verify_cadj()
    verify("gate233", "price199.py")
    verify("pointed-interpolation", "price-interpolation.py")
