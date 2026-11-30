"""Compile the host-free relation-algebra witness on P(P(a))."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import os
import runpy
import sys

folder = Path(__file__).resolve().parent
native = folder.parent / "i0-native"
sys.path.insert(0, str(native))
os.environ["RANK_PRESENTATION"] = "transitive"
import rank as r
import check_formula as cf
from normalize import normalize
from relational import exists, all_in, forall

def represents(relation, body):
    return all_in("x y", "d", r.iff(r.V(relation,"x","y"), body))

def source(marker, algebra="gate"):
    if algebra.startswith("diagonal"):
        return diagonal_source(marker, algebra)
    seed = r.both(r.some("e","F",represents("e", r.M("x","y"))),
                  r.some("e","F",represents("e", r.E("x","y"))))
    product = r.some("z","d",r.both(r.V("R","z","x"),r.V("S","z","y")))
    closure = all_in("R S T","F",r.some("v","F",represents("v",r.no(r.both(product,r.V("T","x","y"))))))
    if algebra.startswith("empty"):
        # By Foundation, a nonempty family F is well-founded. A set r with no
        # members is a literal relation with empty trace on d. Existence need
        # only be imposed for that one member.
        zero = r.some("e","F",r.A("v",r.no(r.M("v","e"))))
        if algebra=="empty-a":
            assert marker in ("ordinal","ordatom","ordlinear")
            zero = r.M("a","F")
        seed = r.both(r.some("e","F",represents("e",r.M("x","y"))),zero)
    if algebra.startswith("split"):
        seed = r.some("e","F",represents("e", r.M("x","y")))
        nand = r.no(r.both(r.V("R","x","y"),r.V("S","x","y")))
        product_definition = represents("v",product)
        if "wide" in algebra:
            # Under the intended witnesses all relations have support in d^2.
            # The reverse implication uses only x,y in d and keeps z bounded.
            product_definition = forall("x y", r.iff(r.V("v","x","y"),product))
        if "seed" in algebra:
            seed = r.some("e","F",forall("x y", r.iff(r.V("e","x","y"),r.both(r.M("x","y"),r.M("y","d")))))
        if "joint" in algebra:
            closure = all_in("R S","F",r.some("u","F",r.some("v","F",all_in("x y","d",
                     r.both(r.iff(r.V("u","x","y"),nand),r.iff(r.V("v","x","y"),product))))))
        else:
            closure = all_in("R S","F",r.both(r.some("v","F",represents("v",nand)),
                                             r.some("v","F",product_definition)))
    preservation = r.each("R","F",forall("x u y v",r.I(r.V("J","x","u"),
                      r.I(r.V("J","y","v"),r.I(r.V("R","x","y"),r.V("R","u","v"))))))
    total = r.each("x","d",r.some("y","d",r.V("J","x","y")))
    double = r.A("x",r.iff(r.M("x","d"),r.each("y","x",r.subset("y","a"))))
    if marker == "ordinal":
        shape = r.ordinal("a")
    elif marker == "ordatom":
        shape = r.both(r.M("a","d"),r.each("x","a",r.trans("x")))
    elif marker == "ordlinear":
        line = r.either(r.E("x","y"),r.either(r.M("x","y"),r.M("y","x")))
        shape = r.both(r.M("a","d"),all_in("x y","a",line))
    elif marker == "successor":
        # A transitive nonempty a closed under x -> x union {x} contains every natural.
        successor = r.A("h",r.iff(r.M("h","z"),r.either(r.M("h","x"),r.E("h","x"))))
        shape = r.both(r.M("a","d"),r.each("x","a",r.some("z","a",successor)))
    elif marker == "singleton":
        # A transitive nonempty singleton-closed a contains every iterated singleton of zero.
        single = r.both(r.M("x","z"),r.each("h","z",r.E("h","x")))
        shape = r.both(r.M("a","d"),r.each("x","a",r.some("z","a",single)))
    else:
        raise ValueError(marker)
    return normalize(exists("a d J F",r.conj(shape,double,r.dc("a"),seed,closure,total,
           preservation,r.some("x","a",r.no(r.V("J","x","x"))))))

def diagonal_source(marker, algebra):
    def mark(name, body):
        return all_in("x y","H",r.iff(r.V(name,"x","y"),body))
    seed = r.some("e","F",mark("e",r.M("x","y")))
    product = r.some("z","H",r.both(r.V("R","z","x"),r.V("S","z","y")))
    negcomp = all_in("R S","F",r.some("v","F",mark("v",r.no(product))))
    diag = r.each("R","F",r.some("v","F",mark("v",r.both(r.E("x","y"),r.V("R","x","x")))))
    if algebra=="diagonal-wide":
        diag = r.each("R","F",r.some("v","F",forall("x y",r.iff(r.V("v","x","y"),r.both(r.E("x","y"),r.V("R","x","x"))))))
    total = r.each("x","H",r.some("y","H",r.V("J","x","y")))
    preservation = r.each("R","F",forall("x u y v",r.I(r.V("J","x","u"),
                          r.I(r.V("J","y","v"),r.I(r.V("R","x","y"),r.V("R","u","v"))))))
    pair_closed = all_in("x y","H",r.V("H","x","y"))
    double = r.A("x",r.iff(r.M("x","d"),r.each("y","x",r.subset("y","a"))))
    return normalize(exists("a d H J F",r.conj(r.M("a","d"),double,r.dc("a"),r.M("d","H"),
           r.trans("H"),pair_closed,seed,negcomp,diag,total,preservation,r.V("J","d","d"),
           r.some("x","a",r.no(r.V("J","x","x"))))))

def main():
    marker = sys.argv[1] if len(sys.argv)>1 else "ordinal"
    algebra = sys.argv[2] if len(sys.argv)>2 else "gate"
    r.TARGET = cf.TARGET = source(marker,algebra)
    assert not r.free(r.TARGET)
    r.HERE = folder
    r.presentation = marker if algebra=="gate" else marker+"-"+algebra
    layout = sys.argv[3] if len(sys.argv)>3 else "cached"
    if layout!="cached":
        r.presentation += "-"+layout
    sys.argv[1:] = [layout]
    runpy.run_path(str(native / "build.py"),run_name="__main__")

if __name__ == "__main__":
    main()

