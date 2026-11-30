"""Native I0 formulas using membership chains of marked histories."""
import json
import os
import sys
import tempfile
import runpy
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

os.environ["RANK_PRESENTATION"] = "transitive"
import rank
import check_formula
from normalize import normalize
from wrappers import targets


def membership_choice(marker):
    r = rank
    comparable = r.either(r.E("y", "z"), r.either(r.M("y", "z"), r.M("z", "y")))
    chain = r.each("y", "C", r.each("z", "C", comparable))
    covered = r.each("i", marker, r.I(r.M("i", "x"), r.some("y", "C", r.M("i", "y"))))
    stop = r.each("x", "A", r.I(r.subset("C", "x"), covered))
    return r.A("A", r.ex("C", r.conj(r.subset("C", "A"), chain, stop)))


def main():
    selected = sys.argv[1:] or ["(2, 1, 0)-left-2"]
    rank.dc = membership_choice
    folder = Path(__file__).resolve().parent
    destination = folder / "normalized"
    best = None
    for label, goal in targets():
        if label not in selected and "all" not in selected:
            continue
        rank.TARGET = check_formula.TARGET = goal
        with tempfile.TemporaryDirectory() as scratch:
            rank.HERE = Path(scratch)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder / "build.py"), run_name="__main__")
            receipt = json.loads((rank.HERE / "transitive-receipt.json").read_text())
            if best is None or receipt["states"] < best:
                best = receipt["states"]
                data = (rank.HERE / "transitive-candidate.tm").read_bytes()
                (destination / "membership-chain.tm").write_bytes(data)
                (destination / "membership-chain.json").write_text(
                    json.dumps(dict(receipt, wrapper=label), indent=2) + "\n")
                print(label, best, flush=True)


if __name__ == "__main__":
    main()

