"""Shorten the printed elementarity formula by checked classical rewrites."""
import argparse
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile

os.environ["RANK_PRESENTATION"] = "transitive"
import rank as r
import check_formula as cf
from wrappers import targets


def words(ops):
    """An isolated producer for each exact numeric subterm of the donor."""
    known = {}
    stack, indices = [], []
    for op in ops:
        if op in ("i3", "i4", "i5"):
            indices.append(op)
            continue
        if op == "value":
            value = ("val", indices.count("i4"), indices.count("i5"), indices.count("i3"))
            word = tuple(indices) + (op,)
            indices.clear()
        elif op in ("one", "push"):
            value, word = int(op == "one"), (op,)
        elif op == "imp":
            right, rw = stack.pop()
            left, lw = stack.pop()
            value, word = r.leaf_pair(left, right), lw + rw + (op,)
        else:
            assert op in ("i1", "two")
            value, word = stack.pop()
            value, word = r.add(value, 1 if op == "i1" else 2), word + (op,)
        stack.append((value, word))
        if value not in known or len(word) < len(known[value]):
            known[value] = word
    assert not indices and len(stack) == 1 and stack[0][1] == tuple(ops)
    return known, stack[0][0]


def logical(t):
    kind, *args = r.tag(t)
    if kind == 0:
        return ("implies", logical(args[0]), logical(args[1]))
    if kind == 2:
        return ("all", args[0], logical(args[1]))
    if kind == 1 and args[0] == args[1]:
        return ("false",)
    return ("leaf", t)


def normal(t):
    if t[0] in ("all", "forall"):
        return (*t[:-1], normal(t[-1]))
    if t[0] != "implies":
        return t
    a, b = normal(t[1]), normal(t[2])
    false = ("false",)
    if a[0] == "implies" and a[2] == false:
        if b == false:
            return a[1]
        if b[0] == "implies" and b[2] == false:
            return normal(("implies", b[1], a[1]))
    return ("implies", a, b)


def synthesize(ops, reuse_equivalent):
    known, original = words(ops)
    by_formula = {}
    # A variable index and a formula can have the same numeral. Both
    # producers have the same register effect, as checked by replay.
    for value, word in known.items():
        if isinstance(value, tuple) and value[0] == "val" or isinstance(value, int) or value[0] in (0, 1, 2, 3):
            ast = logical(value)
            key = normal(ast) if reuse_equivalent else ast
            if key not in by_formula or len(word) < len(by_formula[key]):
                by_formula[key] = word

    def index(i):
        literal = ("one" if i % 2 else "push",) + ("two",) * (i // 2)
        return min((known.get(i, literal), literal), key=len)

    @cache
    def emit(t):
        alternatives = [by_formula[t]] if t in by_formula else []
        if t[0] == "implies":
            alternatives.append(emit(t[1]) + emit(t[2]) + ("imp",))
        elif t[0] == "all":
            alternatives.append(index(t[1]) + emit(t[2]) + ("imp", "two"))
        elif t[0] == "false":
            alternatives.append(("one",))
        return min(alternatives, key=len)

    result = emit(normal(logical(original)))
    output = r.replay(result)[1].term
    assert normal(cf.read(output, [])) == normal(cf.read(original, []))
    return result


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--sweep", action="store_true")
    opts = p.parse_args()
    folder = Path(__file__).resolve().parent
    donor = r.flatten(r.tree((155, 1, 0)))[79:730]
    old_emit, old_check = r.emit, cf.check_formula
    dest = folder / "normalized"
    best = None
    for name, target in targets():
        if not opts.sweep and name != "(2, 1, 0)-left-2":
            continue
        r.TARGET = cf.TARGET = target
        r.emit = old_emit
        baseline = r.program()
        receipt0 = old_check(baseline)
        base_tree = normal(cf.read(r.replay(baseline)[1].term, []))
        def validate(actual):
            assert normal(cf.read(r.replay(actual)[1].term, [])) == base_tree
            return dict(receipt0, checkedClassicalNormalForm=True)
        cf.check_formula = validate
        for reuse in (False, True):
            result = synthesize(donor, reuse)
            def emit(t, env, ops):
                if t == r.DONOR:
                    assert (env["a"], env["d"]) == (0, 1)
                    ops.extend(result)
                else:
                    old_emit(t, env, ops)
            r.emit = emit
            with tempfile.TemporaryDirectory() as scratch:
                r.HERE = Path(scratch)
                sys.argv[1:] = ["cached"]
                with redirect_stdout(StringIO()):
                    runpy.run_path(str(folder / "build.py"), run_name="__main__")
                rec = json.loads((r.HERE / "transitive-receipt.json").read_text())
                if best is None or rec["states"] < best:
                    best = rec["states"]
                    (dest / "boolean.tm").write_bytes((r.HERE / "transitive-candidate.tm").read_bytes())
                    (dest / "boolean.json").write_text(json.dumps(dict(rec, wrapper=name, reuse=reuse, bodyOps=len(result)), indent=2) + "\n")
                    print(name, best, len(result), flush=True)


if __name__ == "__main__":
    main()

