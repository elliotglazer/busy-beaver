"""Search direct radix constructors the Counting emitter can compute by a loop change."""
from pathlib import Path
import json,itertools,hashlib
from functools import lru_cache
from collections import Counter
here=Path(__file__).resolve().parent
direct=json.loads((here/"counting-transfer.json").read_bytes());freq=direct["row_occurrences"]
symbols=sorted(["fst","snd","eq","succ","impl"],key=lambda k:(-freq[k],k))
# Native macro seq119 ends with dec7;inc1;inc1;continue. Repeating inc1 m times
# makes m*Cantor, at exactly 23+m leaves before any fixed residue increments.
def cantor(x,y):return (x+y)*(x+y+1)//2+y
best=None;tested=0;per_m={}
for m in range(6,10):
  atom_pairs=sorted((m*cantor(x,y)+r,r,x,y) for r in range(1,m) for x in range(6) for y in range(6))
  # Each unary constructor fills ONE Cantor-coordinate line. Other same-residue codes are available to atoms.
  @lru_cache(None)
  def free(binres,D,H,dside,daxis,hside,haxis):
   def occupied(r,x,y):
    return r in binres or r==D and (x if dside else y)==daxis or r==H and (x if hside else y)==haxis
   if occupied(3,0,0):return ()
   return tuple(n for n,r,x,y in atom_pairs if n!=3 and not occupied(r,x,y))[:5]
  for C,J,G,D,H in itertools.permutations(range(1,m),5):
   th=(C,J,G,D,H); br=tuple(sorted((C,J,G)))
   if 3 in br:continue
   for dside,daxis,hside,haxis in itertools.product(range(2),repeat=4):
    atoms=free(br,D,H,dside,daxis,hside,haxis)
    if len(atoms)<5:continue
    costs=dict(a=26,b=26,c=26,F=22,T=19,I=23+m,C=23+m+C,J=23+m+J,G=23+m+G,D=19+daxis+23+m+D,It=19+haxis+23+m+H)
    costs.update({k:19+n for k,n in zip(symbols,atoms)})
    emit=sum(freq[k]*costs[k] for k in freq)
    # The logical row has six implications. MP comparison uses one.
    logic=360+6*(m-2);outer=162+(m-2)
    gen=1+26+costs["C"]+2+1
    whole=emit+logic+outer+gen
    tested+=1
    data=(whole,emit,logic,outer,gen,m,th,(dside,daxis,hside,haxis),dict(zip(symbols,atoms)),costs)
    if best is None or whole<best[0]:best=data
    if m not in per_m or whole<per_m[m][0]:per_m[m]=data
print(best[:9],tested)
(here/"counting-radix.json").write_text(json.dumps({"configurations":tested,"best":best,"per_m":per_m},indent=2))

