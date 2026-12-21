#!/usr/bin/env python3
"""Targeted fault injection and small-input tests for FusionController.tex.

Run with python -B -I -S test_controller.py beside the checker and manuscript.
All test mutations are in memory. These exercises supplement the induction
arguments and the full finite closure computation in check_controller.py.
"""
import runpy
from pathlib import Path
from itertools import product
if not __debug__:
    raise SystemExit("Assertions must be enabled.")

here = Path(__file__).resolve().parent
g = runpy.run_path(str(here / "check_controller.py"))
paper = (here / "FusionController.tex").read_text(encoding="utf-8")

def rejects(fn,*args):
    try:
        fn(*args)
    except (AssertionError,KeyError,IndexError):
        return True
    return False


for case,n,clock,*_ in g['CASES']:
    # Exercise each layer directly so fingerprints cannot mask a missed check.
    data,w=g['appendix_inputs'](paper,n)
    words=w.decode().splitlines()
    table=g['read_machine'](data,n)
    t=table.copy()
    t[6,1]=(0,1,6)
    assert rejects(g['local'],t)
    t=table.copy()
    t[0,0]=(0,1,n)
    assert rejects(g['boot'],t,clock)
    t=table.copy()
    wr,m,q=t[117,0]
    t[117,0]=(1-wr,m,q)
    assert rejects(g['closure'],t,n,words)
    assert rejects(g['rows_check'],n,words[:-1]+[words[-1].replace("C","B")])
    assert rejects(g['parse'],"AZZ**+")

    # Execute the emitted register listing, stopping at the indicated label.
    code,start=g['listing'](words)
    def run(pc,final,**registers):
        r={s:0 for s in "OTRBCLSW"}
        r.update(registers)
        for cnt in range(100000):
            if pc==final:
                return tuple(r.values())
            op,yes,no=code[pc]
            slot=op[1]
            if op[0]=="+":
                r[slot]+=1
                pc=yes
            elif r[slot]:
                r[slot]-=1
                pc=yes
            else:
                pc=no
        raise RuntimeError("microstep budget exceeded")
    P=g["P"]
    tests=0
    # Two fields followed by dispatch. Sites 20 and 21 are R tests.
    for tag,e,w,p in product(range(5),range(5),range(5),range(3)):
        assert run(0,20,W=P(tag,P(e,w)),B=p)==(0,0,tag,p+e,0,0,0,w)
        tests+=1
    # The push of zero lies between the second dispatch test and entry.
    for top,s in product(range(7),repeat=2):
        assert run(22,start,T=top,S=s)==(0,0,0,0,0,0,P(top,s),0)
        tests+=1
    # Compare through retries, stopping just before observation.
    obs,mode=code[20][2],code[21][2]
    for top,h,b,s in product(range(5),range(16),range(5),(1,3)):
        result=b if h==2*P(b,top)+1 else 0
        assert run(mode,obs,T=top,C=h,B=b,S=s)==(0,result,0,0,0,0,s,0)
        tests+=1
    # Reset after popping the bottom, preserving the accumulated parameter.
    for bot,w,b in product(range(1,8),range(5),range(4)):
        assert run(obs,0,T=4,S=P(bot,0),C=0,W=w,B=b)==(0,0,0,b,0,0,P(bot+1,0),w+bot)
        tests+=1
    # The terminal test must precede the pop.
    for e,w in product(range(4),repeat=2):
        assert run(0,len(code),S=3,W=P(0,P(e,w)),C=2)==(0,0,0,e,0,0,3,w)
        tests+=1
    print(case, "five faults rejected, all small register runs passed",tests)
