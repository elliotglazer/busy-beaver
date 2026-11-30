"""Combine verified donor-body edits with classical simplifications of Foundation."""
import json
import runpy
import sys
import tempfile
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from boolean_body import normal, synthesize
from local_boolean import candidates, patched
from wrappers import targets
import rank as r
import check_formula as cf


def main():
    folder = Path(__file__).resolve().parent
    out = folder / "normalized"
    incumbent = json.loads((out / "local-boolean.json").read_text())
    machine = r.flatten(r.tree((155,1,0)))
    target = dict(targets())[incumbent["wrapper"]]
    r.TARGET = cf.TARGET = target
    baseline = r.program()
    reference = cf.check_formula(baseline)
    stack, root, _ = r.replay(baseline)
    goal = normal(cf.read(root.term, []))
    foundation = normal(cf.read(stack[1].term, []))
    def check(actual):
        st, end, _ = r.replay(actual)
        assert len(st) == 2
        assert normal(cf.read(st[1].term, [])) == foundation
        assert normal(cf.read(end.term, [])) == goal
        return dict(reference, checkedFoundationNormalForm=True, checkedBodyNormalForm=True)
    cf.check_formula = check
    old_emit = r.emit
    edits = {(a,b): tuple(w) for a,b,w in incumbent["edits"]}
    body = patched(machine[79:730], edits)
    def emit(t, env, ops):
        if t == r.DONOR:
            assert (env["a"],env["d"]) == (0,1)
            ops.extend(body)
        else:
            old_emit(t,env,ops)
    r.emit = emit
    fword = machine[2:50]
    assert machine[:2] == ("clr4", "clr5")
    fm = {synthesize(fword,False), synthesize(fword,True)}
    for places, alt in candidates(fword):
        fm.add(patched(fword,{p:alt for p in places}))
    best = incumbent["states"]
    results = []
    for replacement in sorted(fm):
        def program():
            ops = list(machine[:2]) + list(replacement)
            emit(target,{},ops)
            return ops
        r.program = program
        with tempfile.TemporaryDirectory() as tmp:
            r.HERE = Path(tmp)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder / "build.py"), run_name="__main__")
            receipt = json.loads((r.HERE / "transitive-receipt.json").read_text())
            results.append([list(replacement),receipt["states"]])
            if receipt["states"] < best:
                best = receipt["states"]
                info = dict(receipt, wrapper=incumbent["wrapper"], edits=incumbent["edits"], foundation=list(replacement))
                (out / "foundation-boolean.json").write_text(json.dumps(info,indent=2)+"\n")
                (out / "foundation-boolean.tm").write_bytes((r.HERE / "transitive-candidate.tm").read_bytes())
                print("improved", best, flush=True)
    (out / "foundation-boolean-sweep.json").write_text(json.dumps(results,indent=2)+"\n")
    print(len(results),"Foundation variants", min(s for _,s in results),flush=True)


if __name__ == "__main__":
    main()

