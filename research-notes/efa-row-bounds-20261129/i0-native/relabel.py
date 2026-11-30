"""Re-emit the elementarity subformula with lexical names and check it against the donor."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
import itertools
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile

os.environ["RANK_PRESENTATION"] = "transitive"
import rank
import check_formula
from wrappers import targets


def open_body():
    ops = rank.flatten(rank.tree((155, 1, 0)))[79:730]
    value = rank.replay(ops)[1].term
    def parse(t, names):
        k, *args = rank.tag(t)
        if k == "val":
            return rank.V(*(names[a] for a in args))
        if k == 0:
            return rank.I(parse(args[0], names), parse(args[1], names))
        if k == 1 and args[0] == args[1]:
            return rank.BOT
        if k in (1, 3):
            return (rank.M if k == 1 else rank.E)(*(names[a] for a in args))
        assert k == 2, (k, args)
        i, sub = args
        v = f"v{i}"
        return rank.A(v, parse(sub, {**names, i: v}))
    return parse(value, {0: "a", 1: "d"})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", default="cached")
    parser.add_argument("--all", action="store_true")
    opts = parser.parse_args()
    folder = Path(__file__).resolve().parent
    term = open_body()
    ordinary_emit = rank.emit
    winner = None
    original_args = sys.argv[:]
    for label, goal in targets():
        if not opts.all and label != "(2, 1, 0)-left-2":
            continue
        def expanded(t, env, ops):
            ordinary_emit(term if t == rank.DONOR else t, env, ops)
        rank.emit = expanded
        rank.TARGET = check_formula.TARGET = goal
        with tempfile.TemporaryDirectory() as scratch:
            rank.HERE = Path(scratch)
            sys.argv[1:] = [opts.mode]
            try:
                with redirect_stdout(StringIO()):
                    runpy.run_path(str(folder / "build.py"), run_name="__main__")
            finally:
                sys.argv[:] = original_args
            rec = json.loads((rank.HERE / "transitive-receipt.json").read_text())
            if winner is None or rec["states"] < winner:
                winner = rec["states"]
                out = folder / "normalized"
                (out / "relabel.tm").write_bytes((rank.HERE / "transitive-candidate.tm").read_bytes())
                (out / "relabel.json").write_text(json.dumps(dict(rec, wrapper=label), indent=2) + "\n")
                print(label, rec["states"], rec["ops"], flush=True)


if __name__ == "__main__":
    main()

