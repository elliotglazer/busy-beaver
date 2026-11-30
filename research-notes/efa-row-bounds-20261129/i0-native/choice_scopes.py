"""Place existential binders at the smallest conjunction containing all their occurrences."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import random
import runpy
import sys
import tempfile
from graph_choice import hyperchoice, r, cf, source


def group_costs():
    rng = random.Random(451)
    def tree(items):
        if len(items) == 1:
            return items[0]
        k = rng.randrange(1,len(items))
        return (tree(items[:k]),tree(items[k:]))
    blocks = [[0,1,2,3,8],[4,5,7],[6]]
    for _ in range(65):
        entries = []
        for block in blocks:
            x = list(block)
            rng.shuffle(x)
            entries.append(tree(x))
        rng.shuffle(entries)
        yield tree(entries)
    for _ in range(65):
        x = list(range(9))
        rng.shuffle(x)
        yield tree(x)


def main():
    folder = Path(__file__).resolve().parent
    out = folder / "choice-scopes"
    out.mkdir(exist_ok=True)
    r.dc = lambda marker: hyperchoice(marker,True,True)
    replay = "--replay" in sys.argv
    pinned = json.loads((out/"receipt.json").read_text()) if replay else None
    best = None
    if replay:
        choices=[(0,pinned["order"],pinned["group"])]
    else:
        pool=[]
        for group in group_costs():
            for order in ("a d F J","d J F a","J d F a"):
                r.TARGET = source(order,"square",group=group)
                cost=len(r.program())
                pool.append((cost,order,group))
        choices=sorted(pool,key=lambda x:x[0])[:32]
        choices.extend(pool[::19])
    for _,order,group in choices:
        r.TARGET = cf.TARGET = source(order,"square",group=group)
        assert not r.free(r.TARGET)
        with tempfile.TemporaryDirectory() as tmp:
            r.HERE = Path(tmp)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder/"build.py"),run_name="__main__")
            rec = json.loads((r.HERE/"transitive-receipt.json").read_text())
            data = (r.HERE/"transitive-candidate.tm").read_bytes()
            if replay:
                assert all(pinned[k]==v for k,v in rec.items()) and data==(out/"candidate.tm").read_bytes()
                print(rec["states"],rec["sha256"])
                return
            if best is None or rec["states"] < best:
                best=rec["states"]
                (out/"candidate.tm").write_bytes(data)
                (out/"receipt.json").write_text(json.dumps(dict(rec,order=order,group=group),indent=2)+"\n")
                print(best,rec["ops"],flush=True)


if __name__=="__main__":
    main()

