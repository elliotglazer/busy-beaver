#!/usr/bin/env python3
"""Seven negative controls per table. Checks below the file-hash layer."""
import importlib.util
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
base = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("replay", base/"verify.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)


def rejects(label, action, *args):
    try:
        with redirect_stdout(StringIO()):
            action(*args)
    except AssertionError:
        print("  rejected",label)
        return
    raise AssertionError("accepted "+label)


def altered(table, q, b, new):
    assert table[q,b] != new
    return {**table,(q,b):new}


def same(a,b):
    assert a == b


def check(name):
    n, steps, formula, *_ = v.PROOFS[name]
    print(name)
    body = (base/(name+".tm")).read_bytes().replace(b"\r\n",b"\n")
    table = v.read_machine(body,n)
    layout = (base/(name+".layout")).read_text(encoding="ascii")
    words = formula()
    broken = body.replace(b"44 0 0 L ", b"44 0 1 L ")
    assert broken!=body
    rejects("wrong halt write",v.read_machine,broken,n)
    rejects("cut one move too early",v.boot,table,steps-1)
    rejects("broken unary scan",v.local,altered(table,7,1,(1,1,7)))
    rejects("altered pre-issue state",v.closure,
            altered(table,127,1,(1,1,n)),n,words)
    rejects("altered pre-issue state with separate masks",v.precise,
            altered(table,127,1,(1,1,n)),n,words)
    rejects("wrong guarded word",same,words,words[:-1]+[words[-1]+"+"])
    changed = layout.split()
    changed[3]=changed[4]
    assert changed[3]!=layout.split()[3]
    rejects("substituted header for entry",same,table,v.connect(" ".join(changed),words,n))


if __name__=="__main__":
    for case in v.PROOFS:
        check(case)
    print("All fourteen negative controls passed.")
