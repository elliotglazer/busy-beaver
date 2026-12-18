"""Supplementary finite examples for the arithmetic of Lemma 2 in reinhardt229.pdf."""
import itertools
from pathlib import Path
from hashlib import sha256
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else here
raw=(src/"machine.tbl").read_bytes()
assert sha256(raw).hexdigest()=="d16cf84ac81efef5d87dd8169f9d4b8e8df630b18b6b7d9a6b96200fb993ae8a"
table=[line.split() for line in raw.decode().splitlines()]
def words(values,pad):
    return "1"*pad+"00"+"".join("1"*(1+n)+"0" for n in values)+"000"
def probe(values,pad,slot,dec):
    tape=list(words(values,pad))
    k=0
    q=(18 if dec else 8)+slot
    path=[]
    while k>=0:
        assert k<len(tape)
        step=table[q][int(tape[k])]
        tape[k]=step[0]
        k+=1 if step[1]=="L" else -1
        q=int(step[2:])
        path.append(q)
        assert len(path)<=20*(30+pad+sum(values))
    giving_zero=dec and values[slot]==0
    assert q==(28 if giving_zero else 27)
    expected=list(values)
    if not giving_zero:
        expected[slot]+= -1 if dec else 1
    after=words(expected,pad+(not giving_zero))
    assert "".join(tape).rstrip("0")==after.rstrip("0"), (values,pad,slot,dec)
    return len(path)

count=0
maximum=0
for values in itertools.chain(itertools.product((0,1),repeat=9),[(100,)*9,tuple(range(9)),tuple(reversed(range(9)))],(tuple(43*(i==j) for i in range(9)) for j in range(9))):
    for pad in ((0,1,149) if max(values)>1 else (0,1)):
        for slot in range(9):
            for dec in (False,True):
                maximum=max(maximum,probe(values,pad,slot,dec))
                count+=1
print("arithmetic probes",count,"maximum steps",maximum)
