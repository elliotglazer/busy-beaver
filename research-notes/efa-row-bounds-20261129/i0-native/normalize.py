"""Compile classical simplifications of the native I0 sentence in a separate directory."""
from pathlib import Path
import runpy
import sys
import rank


def normalize(term):
    kind = term[0]
    if kind == "all":
        return rank.A(term[1], normalize(term[2]))
    if kind != "imp":
        return term
    a, b = map(normalize, term[1:])
    a_neg = a[0] == "imp" and a[2] == rank.BOT
    b_neg = b[0] == "imp" and b[2] == rank.BOT
    if a_neg and b == rank.BOT:
        return a[1]
    if a_neg and b_neg:
        return normalize(rank.I(b[1], a[1]))
    return rank.I(a, b)


def main():
    folder = Path(__file__).resolve().parent
    target = normalize(rank.TARGET)
    assert not rank.free(target)
    rank.TARGET = target
    rank.HERE = folder / "normalized"
    rank.HERE.mkdir(exist_ok=True)
    runpy.run_path(str(folder / "build.py"), run_name="__main__")


if __name__ == "__main__":
    main()

