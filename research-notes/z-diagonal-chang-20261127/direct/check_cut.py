"""Decode the replaced donor suffix symbolically against Chang's literal gateBody source."""
from pathlib import Path
import re
from ports import bind, mapped, S, removed
from intake import ops
from frozen_formula import I, E, M, Q, N, check_ops

def original_gate():
    here = Path(__file__).resolve().parent.parent
    raw = (here / "upstream-logic/Calculus/Generic/Logic.lean").read_text(encoding="utf8")
    body = raw.split("def gateBody ", 1)[1].split(":=", 1)[1].split("def qGate ", 1)[0]
    words = re.findall(r"K\.(?:imp|all|mem|bot)|\b[adh]\b",body)
    stream = iter(words)
    def read():
        op = next(stream)
        if op == "K.bot":
            return 1
        if not op.startswith("K."):
            return {"a":"A", "d":"D", "h":"H"}[op]
        left = read()
        right = read()
        return {"K.imp":I,"K.all":Q,"K.mem":M}[op](left,right)
    body = read()
    assert list(stream) == []
    eq = E("H","D")
    mem = M("H","D")
    return N(I(I(eq,Q("A",eq)),I(I(mem,Q("A",mem)),Q("A",body))))

def run():
    check_ops(ops[164:],original_gate())
    lower = mapped(bind[164][1])
    upper = mapped(bind[304][2])
    external = []
    for i,inst in enumerate(S["cfg"]):
        if i in removed or lower <= i < upper:
            continue
        end = 1 if inst[0] in ("jump","halt") else 2
        for j in inst[end:]:
            if lower <= j < upper: external.append((i,j))
    assert external and all(j == lower for i,j in external)
    return {"original_g_operations":len(ops[164:]),"protected_operations":164,"source_range":[lower,upper],"incoming_sources":external}

if __name__ == "__main__":
    print(run())
