"""Present marked dependent choice as a directed-graph principle on looped vertices."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import runpy
import sys
import tempfile

from singleton_relation import r, cf, source, all_in


def choice(marker, graph_marks=False, transpose=False, reorder=False):
    def edge(x,y):
        return r.V("g",y,x) if transpose else r.V("g",x,y)
    def mark(i,x):
        return edge(i,x) if graph_marks else r.M(i,x)
    clique = all_in("u v","C",r.either(edge("u","v"),edge("v","u")))
    upper = r.each("u","C",edge("u","x"))
    hit = r.some("u","C",mark("i","u"))
    if reorder:
        blocked = r.each("i",marker,r.I(r.no(hit),r.A("x",r.I(mark("i","x"),
                     r.I(edge("x","x"),r.no(upper))))))
    else:
        covered = r.each("i",marker,r.I(mark("i","x"),hit))
        blocked = r.A("x",r.I(edge("x","x"),r.I(upper,covered)))
    return r.A("g",r.ex("C",r.both(clique,blocked)))


def hyperchoice(marker, reverse=False, expanded=False):
    compatible = r.some("w","g",r.both(r.M("u","w"),r.M("v","w")))
    clique = all_in("u v","C",compatible)
    hit = r.some("u","C",r.M("i","u"))
    if expanded:
        new = r.some("x","w",r.M("i","x"))
        no_new = r.each("i",marker,r.I(new,hit))
    else:
        no_new = r.each("x","w",r.each("i",marker,r.I(r.M("i","x"),hit)))
    blocked = r.each("w","g",r.I(r.subset("C","w"),no_new))
    return r.A("g",r.ex("C",r.both(blocked,clique) if reverse else r.both(clique,blocked)))


def main():
    folder = Path(__file__).resolve().parent
    hyper = "--hyper" in sys.argv
    out = folder / ("hyper-choice" if hyper else "graph-choice")
    out.mkdir(exist_ok=True)
    replay = "--replay" in sys.argv
    pinned = json.loads((out/"receipt.json").read_text()) if replay else None
    best = None
    trials = []
    from itertools import product
    for order,seed,marks,transposed,reordered in product(
            ("a d F J","a F d J","F J a d"),("square","conditional"),((False,) if hyper else (False,True)),(False,True),(False,True)):
        params = [order,seed,marks,transposed,reordered]
        if replay and params != pinned["parameters"]:
            continue
        r.dc = lambda marker: hyperchoice(marker,transposed,reordered) if hyper else choice(marker,marks,transposed,reordered)
        r.TARGET = cf.TARGET = source(order,seed)
        with tempfile.TemporaryDirectory() as tmp:
            r.HERE = Path(tmp)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder/"build.py"),run_name="__main__")
            receipt = json.loads((r.HERE/"transitive-receipt.json").read_text())
            data = (r.HERE/"transitive-candidate.tm").read_bytes()
            if replay:
                assert all(pinned[k] == v for k,v in receipt.items()) and data == (out/"candidate.tm").read_bytes()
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

