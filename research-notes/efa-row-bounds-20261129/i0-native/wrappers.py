"""Select the smallest verified graft among equivalent wrappers of the I0 axiom."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations
from pathlib import Path
import hashlib
import json
import os
import runpy
import sys
import tempfile

os.environ["RANK_PRESENTATION"] = "transitive"
import rank
import check_formula
from normalize import normalize


def targets():
    a, d = "a", "d"
    double = rank.A("x", rank.iff(rank.M("x", d), rank.each("y", "x", rank.subset("y", a))))
    atoms = [rank.M(a, d), rank.dc(a), rank.DONOR]
    for order in permutations(range(len(atoms))):
        terms = [atoms[i] for i in order]
        for side in ("left", "right"):
            def join(ts):
                if len(ts) == 1:
                    return ts[0]
                if side == "left":
                    return rank.both(join(ts[:-1]), ts[-1])
                return rank.both(ts[0], join(ts[1:]))
            # The unique double powerset exists in ZF.
            wrappers = [
                rank.ex(a, rank.A(d, rank.I(double, join(terms)))),
                rank.ex(a, rank.ex(d, join([double, *terms]))),
                rank.ex(d, rank.ex(a, join([*terms, double]))),
            ]
            for index, term in enumerate(wrappers):
                yield f"{order}-{side}-{index}", normalize(term)


def main():
    folder = Path(__file__).resolve().parent
    out = folder / "normalized"
    out.mkdir(exist_ok=True)
    target_file = out / "wrapper-receipt.json"
    best = float("inf")
    seen = set()
    results = []
    selected = sys.argv[1] if len(sys.argv) > 1 else None
    with tempfile.TemporaryDirectory() as scratch:
        rank.HERE = Path(scratch)
        for name, term in targets():
            if selected and name != selected:
                continue
            if term in seen:
                continue
            seen.add(term)
            rank.TARGET = check_formula.TARGET = term
            assert not rank.free(term)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder / "build.py"), run_name="__main__")
            receipt = json.loads((rank.HERE / "transitive-receipt.json").read_text())
            results.append([name, receipt["states"]])
            if receipt["states"] < best:
                best = receipt["states"]
                table = (rank.HERE / "transitive-candidate.tm").read_bytes()
                assert hashlib.sha256(table).hexdigest() == receipt["sha256"]
                (out / "wrapper.tm").write_bytes(table)
                target_file.write_text(json.dumps(dict(receipt, wrapper=name), indent=2) + "\n")
                print(name, best, flush=True)
    if not results:
        raise ValueError("No matching wrapper selected")
    if selected is None:
        (out / "wrapper-sweep.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()

