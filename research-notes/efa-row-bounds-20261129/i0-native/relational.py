"""Native binary-relation calculus for elementarity of a marked set in a larger host."""
from contextlib import redirect_stdout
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
from normalize import normalize


def exists(names, body):
    for name in reversed(names.split()):
        body = r.ex(name, body)
    return body


def all_in(names, host, body):
    for name in reversed(names.split()):
        body = r.each(name, host, body)
    return body


def forall(names, body):
    for name in reversed(names.split()):
        body = r.A(name, body)
    return body


def represents(relation, body):
    return all_in("x y", "H", r.iff(r.V(relation,"x","y"), body))


def source(universal=False, order="a d H J F", seed_mode="separate"):
    # Witnesses for membership and identity on H. Only traces on H matter.
    second = all_in("x y","H",r.V("e","x","y")) if universal else represents("e", r.E("x","y"))
    seed = r.both(r.some("e","F",represents("e", r.M("x","y"))), r.some("e","F",second))
    if seed_mode == "conditional":
        assert universal
        seed = r.A("switch",r.some("e","F",represents("e",r.I(r.M("switch","H"),r.M("x","y")))))
    # NAND of (converse(R) composed with S) and T.
    product = r.some("z","H",r.both(r.V("R","z","x"),r.V("S","z","y")))
    closure = all_in("R S T","F",r.some("v","F",represents("v",r.no(r.both(product,r.V("T","x","y"))))))
    preserv = r.each("R","F",forall("x u y v",r.I(r.V("J","x","u"),
                     r.I(r.V("J","y","v"),r.I(r.V("R","x","y"),r.V("R","u","v"))))))
    total = r.each("x","H",r.some("y","H",r.V("J","x","y")))
    pair_closed = all_in("x y","H",r.V("H","x","y"))
    double = r.A("x",r.iff(r.M("x","d"),r.each("y","x",r.subset("y","a"))))
    # j(d)=d and moving a member of a restrict the resulting elementary map.
    return normalize(exists(order,r.conj(
        r.M("a","d"), double, r.dc("a"), r.M("d","H"), r.trans("H"),
        pair_closed, seed, closure, total, preserv, r.V("J","d","d"),
        r.some("x","a",r.no(r.V("J","x","x"))))))


def main():
    folder = Path(__file__).resolve().parent
    universal = "--universal" in sys.argv
    out = folder / ("relational-universal" if universal else "relational")
    out.mkdir(exist_ok=True)
    r.TARGET = cf.TARGET = source(universal)
    assert not r.free(r.TARGET)
    with tempfile.TemporaryDirectory() as tmp:
        r.HERE = Path(tmp)
        sys.argv[1:] = ["cached"]
        with redirect_stdout(StringIO()):
            runpy.run_path(str(folder / "build.py"),run_name="__main__")
        for old,new in [("transitive-receipt.json","receipt.json"),("transitive-candidate.tm","candidate.tm")]:
            (out / new).write_bytes((r.HERE / old).read_bytes())
        print((out / "receipt.json").read_text())


if __name__ == "__main__":
    main()

