"""Optimize address-register issue order; replay the exact unchanged native formula."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations
from pathlib import Path
import json
import runpy
import sys
import tempfile
from singleton_relation import source, r, cf

folder = Path(__file__).resolve().parent
out = folder / "issue-orders"
out.mkdir(exist_ok=True)
parent = json.loads((folder / "singleton" / "receipt.json").read_text())
r.TARGET = cf.TARGET = source(parent["order"],parent["seed"])
original = tuple(r.program())
reference = r.replay(original)[1].term
groups = []
for stop, item in enumerate(original):
    if item != "value":
        continue
    start = stop
    while start and original[start-1] in ("i3","i4","i5"):
        start -= 1
    groups.append((start,stop))

orders = list(permutations(("i3","i4","i5")))
def schedule(word, order, interleave):
    counts = [word.count(x) for x in order]
    if interleave:
        return tuple(x for n in range(max(counts)) for x,count in zip(order,counts) if count>n)
    return tuple(x for x,count in zip(order,counts) for _ in range(count))

def trial(choices):
    ops = list(original)
    for (start,stop),(order,interleave) in zip(groups,choices):
        if start < stop:
            ops[start:stop] = schedule(original[start:stop],order,interleave)
    assert r.replay(ops)[1].term == reference
    r.program = lambda: ops
    with tempfile.TemporaryDirectory() as tmp:
        r.HERE = Path(tmp)
        sys.argv[1:] = ["cached"]
        with redirect_stdout(StringIO()):
            runpy.run_path(str(folder / "build.py"),run_name="__main__")
        rec = json.loads((r.HERE / "transitive-receipt.json").read_text())
        data = (r.HERE / "transitive-candidate.tm").read_bytes()
    return rec, data

def main():
    patterns = [(o,i) for o in orders for i in (False,True)]
    base = [(("i4","i5","i3"),False)]*len(groups)
    best = parent["states"]
    winning = base
    runs = []
    seen = set()
    def try_choices(trial_choices):
        nonlocal best,winning
        key = tuple(schedule(original[a:b],o,i) if a<b else ()
                    for (a,b),(o,i) in zip(groups,trial_choices))
        if key in seen:
            return
        seen.add(key)
        rec,data = trial(trial_choices)
        runs.append(rec["states"])
        if rec["states"] < best:
            best,winning = rec["states"], list(trial_choices)
            info = dict(rec,registerOrders=winning,sourceOrder=parent["order"],seed=parent["seed"])
            (out/"receipt.json").write_text(json.dumps(info,indent=2)+"\n")
            (out/"candidate.tm").write_bytes(data)
            print("states",best,"after",len(runs),"trials",flush=True)
    for p in patterns:
        try_choices([p]*len(groups))
    for position in sorted(range(len(groups)),key=lambda i:groups[i][0]-groups[i][1]):
        for p in patterns:
            c = winning[:]
            c[position] = p
            try_choices(c)
    (out/"sweep.json").write_text(json.dumps(runs)+"\n")

if __name__ == "__main__":
    if "--replay" in sys.argv:
        expected = json.loads((out/"receipt.json").read_text())
        rec,data = trial(expected["registerOrders"])
        assert all(expected[k] == v for k,v in rec.items())
        assert data == (out/"candidate.tm").read_bytes()
        print(rec["states"],rec["sha256"])
    else:
        main()

