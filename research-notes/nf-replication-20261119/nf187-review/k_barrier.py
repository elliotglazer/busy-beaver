from itertools import product
from pathlib import Path
import re
d=range(4)
def eq(x,y): return (x==3)==(y==3)
def app(x,y): return (0,y,1,3)[x]
def k(x): return (0,2,0,3)[x]
for x,y,z in product(d,repeat=3):
    assert not eq(x,y) or eq(app(z,x),app(z,y))
    assert not eq(x,y) or (eq(k(x),k(y)) and eq(k(y),k(x)))
    assert eq(k(x),k(y))==eq(x,y)
    assert eq(app(k(x),y),x)
    assert eq(app(app(k(x),y),z),app(x,z))
    w = k(x) if x==y else 0
    assert not eq(app(y,w),app(x,w)) or eq(x,y)
    assert not (eq(x,y) and eq(x,z)) or eq(z,y)
assert eq(0,1) and not eq(app(0,3),app(1,3))
src=Path(__file__).resolve().parents[1]/"NF_AxCount_194/lean/upstream/NumericalEmitterMacros.lean"
cost={}
def size(s): return cost[s] if s.startswith("seq") else 1
for n,l,r in re.findall(r"def (seq\d+) : Code := \.seq \(([^)]+)\) \(([^)]+)\)",src.read_text(encoding="utf8")): cost[n]=size(l)+size(r)
print({n:cost["seq"+str(n)] for n in (168,166,121,119,180)})

