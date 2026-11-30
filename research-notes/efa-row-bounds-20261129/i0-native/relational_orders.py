"""Choose label order for the closed binary-relation I0 axiom."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations
from pathlib import Path
import json
import runpy
import sys
import tempfile
from relational import source, r, cf


def main():
    folder = Path(__file__).resolve().parent
    out = folder / "relational-orders"
    out.mkdir(exist_ok=True)
    estimates = []
    for order in permutations("adHJF"):
        for mode in ("conditional", "separate"):
            o = " ".join(order)
            r.TARGET = source(True,o,mode)
            ops = r.program()
            estimates.append((len(ops),o,mode))
    # Retain both seed formulas and compare each against several labelings.
    choices = set()
    for mode in ("conditional", "separate"):
        choices.update(sorted(e for e in estimates if e[2] == mode)[:15])
    results = []
    best = None
    for _,order,mode in sorted(choices):
        r.TARGET = cf.TARGET = source(True,order,mode)
        with tempfile.TemporaryDirectory() as tmp:
            r.HERE = Path(tmp)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder / "build.py"),run_name="__main__")
            receipt = json.loads((r.HERE / "transitive-receipt.json").read_text())
            results.append([order,mode,receipt["ops"],receipt["states"]])
            if best is None or receipt["states"] < best:
                best = receipt["states"]
                (out / "candidate.tm").write_bytes((r.HERE / "transitive-candidate.tm").read_bytes())
                (out / "receipt.json").write_text(json.dumps(dict(receipt,order=order,seed=mode),indent=2)+"\n")
                print(order,mode,best,flush=True)
    (out / "sweep.json").write_text(json.dumps(results,indent=2)+"\n")


if __name__ == "__main__":
    main()

