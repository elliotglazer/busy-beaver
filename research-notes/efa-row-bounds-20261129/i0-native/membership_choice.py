"""Marked dependent choice using membership to order the vertices of a branch."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
import json
import runpy
import sys
import tempfile

from graph_choice import r, cf, source, all_in


def membership_choice(marker, variant, flip):
    u, v = ("v", "u") if flip else ("u", "v")
    comp = r.either(r.M(u,v),r.M(v,u))
    comparable = r.I(r.no(comp),r.E(u,v)) if variant % 2 else r.I(r.no(r.E(u,v)),comp)
    clique = all_in("u v","C",comparable)
    marks = r.each("i",marker,r.I(r.M("i","x"),r.some("u","C",r.M("i","u"))))
    upper = r.each("x","g",r.I(r.subset("C","x"),marks))
    clauses = [r.subset("C","g"),clique,upper]
    if variant >= 2:
        clauses = [r.each("u","C",r.both(r.M("u","g"),r.each("v","C",comparable))),upper]
    if flip:
        clauses.reverse()
    return r.A("g",r.ex("C",r.conj(*clauses)))


def main():
    folder = Path(__file__).resolve().parent
    out = folder / "membership-choice"
    out.mkdir(exist_ok=True)
    replay = "--replay" in sys.argv
    pinned = json.loads((out/"receipt.json").read_text()) if replay else None
    trials = []
    best = None
    for order,variant,flip in product(("a d F J","a F d J","F J a d"),range(4),(False,True)):
        params = [order,variant,flip]
        if replay and params != pinned["parameters"]:
            continue
        r.dc = lambda marker: membership_choice(marker,variant,flip)
        r.TARGET = cf.TARGET = source(order,"square")
        with tempfile.TemporaryDirectory() as tmp:
            r.HERE = Path(tmp)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder/"build.py"),run_name="__main__")
            receipt = json.loads((r.HERE/"transitive-receipt.json").read_text())
            data = (r.HERE/"transitive-candidate.tm").read_bytes()
        if replay:
            assert all(pinned[k] == v for k,v in receipt.items())
            assert (out/"candidate.tm").read_bytes() == data
            print(receipt["states"],receipt["sha256"])
            return
        trials.append([*params,receipt["states"]])
        if best is None or receipt["states"] < best:
            best = receipt["states"]
            (out/"candidate.tm").write_bytes(data)
            (out/"receipt.json").write_text(json.dumps(dict(receipt,parameters=params),indent=2)+"\n")
            print(best,params,flush=True)
    (out/"sweep.json").write_text(json.dumps(trials)+"\n")


if __name__ == "__main__":
    main()
