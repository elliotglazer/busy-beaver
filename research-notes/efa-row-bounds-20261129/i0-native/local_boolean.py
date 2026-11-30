"""Search local truth-preserving rewrites while keeping other donor instructions literal."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import json
import os
import runpy
import sys
import tempfile
from contextlib import redirect_stdout
from io import StringIO

from boolean_body import normal, synthesize
import rank as r
import check_formula as cf
from wrappers import targets


@dataclass
class Entry:
    value: object
    start: int
    end: int
    children: tuple = ()


def regions(ops):
    stack, args = [], []
    for i, op in enumerate(ops):
        if op in ("i3", "i4", "i5"):
            args.append(op)
        elif op in ("value", "one", "push"):
            if op == "value":
                v = ("val", args.count("i4"), args.count("i5"), args.count("i3"))
                stack.append(Entry(v, i - len(args), i+1))
                args.clear()
            else:
                stack.append(Entry(int(op == "one"), i, i+1))
        elif op == "imp":
            b, a = stack.pop(), stack.pop()
            stack.append(Entry(r.leaf_pair(a.value, b.value), a.start, i+1, (a,b)))
        else:
            assert op in ("i1","two")
            a = stack.pop()
            stack.append(Entry(r.add(a.value, 1 if op == "i1" else 2), a.start, i+1, (a,)))
    assert len(stack) == 1 and not args
    def walk(node):
        yield node.start, node.end
        k = r.tag(node.value)[0]
        if k == 0 and len(node.children) == 2:
            for child in node.children:
                yield from walk(child)
        if k == 2 and ops[node.end-1] == "two" and len(node.children[0].children) == 2:
            yield from walk(node.children[0].children[1])
    yield from walk(stack[0])


def candidates(ops):
    grouped = {}
    for a,b in regions(ops):
        if not 6 <= b-a <= 240:
            continue
        word = ops[a:b]
        alt = synthesize(word, True)
        if len(alt) >= len(word):
            continue
        grouped.setdefault((word,alt), set()).add((a,b))
    for (word,alt), locations in grouped.items():
        yield tuple(sorted(locations)), alt


def patched(original, edits):
    position = 0
    out = []
    for (a,b), alternative in sorted(edits.items()):
        if a < position:
            raise ValueError("overlapping rewrites")
        out.extend(original[position:a])
        out.extend(alternative)
        position = b
    return tuple(out) + original[position:]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=100)
    options = parser.parse_args()
    folder = Path(__file__).resolve().parent
    origin = r.flatten(r.tree((155,1,0)))[79:730]
    label = "(2, 1, 0)-left-2"
    target = dict(targets())[label]
    r.TARGET = cf.TARGET = target
    baseline = r.program()
    audit = cf.check_formula(baseline)
    reference = normal(cf.read(r.replay(baseline)[1].term, []))
    original_emit = r.emit
    def verify(ops):
        assert normal(cf.read(r.replay(ops)[1].term, [])) == reference
        return dict(audit, checkedClassicalNormalForm=True)
    cf.check_formula = verify
    opts = sorted(candidates(origin), key=lambda e: -sum(b-a-len(e[1]) for a,b in e[0]))
    print("distinct rewrite groups", len(opts), flush=True)
    out = folder / "normalized"
    best = json.loads((out / "wrapper-receipt.json").read_text())["states"]
    selected = {}
    trials = []
    for places, alt in opts[:options.limit]:
        # Test overlapping alternatives by replacing earlier edits inside them.
        changes = {pos:part for pos,part in selected.items()
                   if all(pos[1] <= a or b <= pos[0] for a,b in places)}
        changes.update({pos:alt for pos in places})
        code = patched(origin, changes)
        def emit(t, env, dest):
            if t == r.DONOR:
                assert (env["a"],env["d"]) == (0,1)
                dest.extend(code)
            else:
                original_emit(t,env,dest)
        r.emit = emit
        with tempfile.TemporaryDirectory() as tmp:
            r.HERE = Path(tmp)
            sys.argv[1:] = ["cached"]
            with redirect_stdout(StringIO()):
                runpy.run_path(str(folder / "build.py"), run_name="__main__")
            receipt = json.loads((r.HERE / "transitive-receipt.json").read_text())
            trials.append((places, len(code), receipt["states"]))
            if receipt["states"] < best:
                best = receipt["states"]
                selected = changes
                (out / "local-boolean.tm").write_bytes((r.HERE / "transitive-candidate.tm").read_bytes())
                info = dict(receipt, wrapper=label, edits=[[a,b,list(s)] for (a,b),s in sorted(changes.items())])
                (out / "local-boolean.json").write_text(json.dumps(info,indent=2)+"\n")
                print("improved", best, "body operations",len(code),flush=True)
    (out / "local-boolean-sweep.json").write_text(json.dumps(trials,indent=2)+"\n")


if __name__ == "__main__":
    main()

