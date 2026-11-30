"""Host-free I0 candidate using a transitive marker closed under singletons."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import hashlib
import runpy
import sys
import tempfile

from relational import r, cf, all_in, exists, forall, normalize


def source(order="a d J F", seed_mode="conditional", clause_order=None, group=None):
    def represents(name, term):
        return all_in("x y","d",r.iff(r.V(name,"x","y"),term))
    mem = r.M("x","y")
    if seed_mode == "square":
        seed = r.both(r.M("d","F"),r.some("v","F",represents("v",mem)))
    elif seed_mode == "conditional":
        seed = r.A("switch",r.some("v","F",represents("v",r.I(r.M("switch","d"),mem))))
    else:
        second = (all_in("x y","d",r.V("v","x","y")) if seed_mode == "universal"
                  else represents("v",r.E("x","y")))
        seed = r.both(r.some("v","F",represents("v",mem)),r.some("v","F",second))
    product = r.some("z","d",r.both(r.V("R","z","x"),r.V("S","z","y")))
    closure = all_in("R S T","F",r.some("v","F",represents("v",r.no(r.both(product,r.V("T","x","y"))))))
    preserv = r.each("R","F",forall("x u y v",r.I(r.V("J","x","u"),
                     r.I(r.V("J","y","v"),r.I(r.V("R","x","y"),r.V("R","u","v"))))))
    total = r.each("x","d",r.some("y","d",r.V("J","x","y")))
    double = r.A("x",r.iff(r.M("x","d"),r.each("y","x",r.subset("y","a"))))
    clauses = [r.M("a","d"),double,r.dc("a"),
        r.each("x","a",r.V("a","x","x")),seed,closure,total,preserv,
        r.some("x","a",r.no(r.V("J","x","x")))]
    if clause_order is not None:
        assert sorted(clause_order) == list(range(len(clauses)))
        clauses = [clauses[i] for i in clause_order]
    if group is not None:
        labels = order.split()
        assert {v for t in clauses for v in r.free(t)} == set(labels)
        def leaves(node):
            if isinstance(node,int):
                return [node]
            return leaves(node[0])+leaves(node[1])
        assert sorted(leaves(group)) == list(range(len(clauses)))
        support = {v:{i for i,t in enumerate(clauses) if v in r.free(t)} for v in labels}
        def join(node):
            indices = set(leaves(node))
            if isinstance(node,int):
                local = [v for v in labels if support[v] == indices]
                term = clauses[node]
            else:
                left,right = node
                lset,rset = set(leaves(left)),set(leaves(right))
                local = [v for v in labels if support[v] <= indices
                         and support[v] & lset and support[v] & rset]
                term = r.both(join(left),join(right))
            return exists(" ".join(local),term)
        return normalize(join(group))
    return normalize(exists(order,r.conj(*clauses)))


def main():
    folder = Path(__file__).resolve().parent
    square = "--square" in sys.argv
    out = folder / ("square" if square else "singleton")
    out.mkdir(exist_ok=True)
    best = None
    trials = []
    from itertools import permutations
    replay = "--replay" in sys.argv
    pinned = json.loads((out / "receipt.json").read_text()) if replay else None
    for order in permutations("adJF"):
        for seed in (("square",) if square else ("conditional","universal","identity")):
            order_text = " ".join(order)
            if replay and (order_text, seed) != (pinned["order"], pinned["seed"]):
                continue
            r.TARGET = cf.TARGET = source(order_text, seed)
            assert not r.free(r.TARGET)
            with tempfile.TemporaryDirectory() as tmp:
                r.HERE = Path(tmp)
                sys.argv[1:] = ["cached"]
                with redirect_stdout(StringIO()):
                    runpy.run_path(str(folder / "build.py"),run_name="__main__")
                receipt = json.loads((r.HERE / "transitive-receipt.json").read_text())
                if replay:
                    data = (r.HERE / "transitive-candidate.tm").read_bytes()
                    assert data == (out / "candidate.tm").read_bytes()
                    assert all(pinned[k] == v for k,v in receipt.items())
                    assert hashlib.sha256(data).hexdigest() == pinned["sha256"]
                    lines = [row.split() for row in data.decode().splitlines()]
                    size = pinned["states"]
                    assert len(lines) == 2*size
                    assert all(len(row) == 5 and int(row[0]) == n//2 and int(row[1]) == n%2
                               and row[2] in ("0","1") and row[3] in ("L","R")
                               and 0 <= int(row[4]) <= size for n,row in enumerate(lines))
                    print(size, "states;", len(lines), "rows;",
                          sum(int(row[4]) == size for row in lines), "halting edges;", pinned["sha256"])
                    return
                trials.append((order_text,seed,receipt["states"]))
                if best is None or receipt["states"] < best:
                    best = receipt["states"]
                    (out / "candidate.tm").write_bytes((r.HERE / "transitive-candidate.tm").read_bytes())
                    (out / "receipt.json").write_text(json.dumps(dict(receipt,order=order_text,seed=seed),indent=2)+"\n")
                    print(order_text,seed,best,flush=True)
    (out / "sweep.json").write_text(json.dumps(trials,indent=2)+"\n")


if __name__ == "__main__":
    main()

