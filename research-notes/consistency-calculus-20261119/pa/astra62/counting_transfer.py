"""Price stable16 under the Counting native 2*Cantor implication and application."""
import json,itertools,re,hashlib
from pathlib import Path
from collections import Counter
here=Path(__file__).resolve().parent
up=here.parents[2]/"nf-replication-20261119/NF_AxCount_194/lean/upstream"
rows=json.loads((here/"cartesian-iterator16.json").read_bytes())["schemas"]
def canonical(t):
 if isinstance(t,str):return t
 k,a,b=t
 if k=="Aux" and isinstance(a,list) and a[0]=="J" and b=="F":
  return ("G",canonical(a[1]),canonical(a[2]))
 if k in ("It","Aux"):assert b=="T";return ("D" if k=="Aux" else k,canonical(a))
 return k,canonical(a),canonical(b)
rows={k:canonical(v) for k,v in rows.items()}
freq=Counter()
def collect(t):
 if isinstance(t,str):freq[t]+=1
 else:
  freq[t[0]]+=1
  for v in t[1:]:collect(v)
for t in rows.values():collect(t)
def cn(x,y):return (x+y)*(x+y+1)//2+y
def ac(x,y):return 2*cn(x,y)+1
defs={}
for name,l,r in re.findall(r"def (seq\d+) : Code := \.seq \(([^)]+)\) \(([^)]+)\)",(up/"NumericalEmitterMacros.lean").read_text(encoding="utf8")):
 def sz(v):return defs[v] if v.startswith("seq") else 1
 defs[name]=sz(l)+sz(r)
mac={k:defs["seq"+str(i)] for k,i in {"Z":171,"c":168,"a":166,"b":121,"I":119,"clear4":224}.items()}
mac["A"]=mac["I"]+1
assert [mac[k] for k in ("Z","a","b","c","I","A","clear4")]==[19,26,26,26,25,26,2]
# primary P(f,g)=A(f,g+w), or A(f+w,g); the other two binary tags use the
# even/odd inner pairing respectively on a single fixed coordinate.
constants=sorted(set(freq)-set(["a","b","c","F","T","I","C","J","G","D","It"]),key=lambda k:(-freq[k],k))
assert len(constants)==5
opts=[]
for perm in itertools.permutations(["C","J","G"]):
 primary,secondary,tertiary=perm
 for side in ("x","y"):
  for w in range(3,6):
   for kB,kD,kIt in itertools.permutations(range(w),3):
    for b0,d0,i0 in itertools.product(range(4), repeat=3):
     def reserved(x,y):
      tag,val=(y,x) if side=="y" else (x,y)
      return tag>=w or tag==kB and val>=b0 or tag==kD and val>=d0 or tag==kIt and val>=i0
     if reserved(1,0):continue
     atoms=sorted(ac(x,y) for n in range(10) for x in range(n+1) for y in [n-x] if not reserved(x,y) and ac(x,y)!=3)[:5]
     if len(atoms)<5:continue
     cost={"a":26,"b":26,"c":26,"I":25,"F":22,"T":19,
           primary:26+w,secondary:25+26+19+kB+b0,tertiary:26+26+19+kB+b0,
           "D":26+19+kD+d0,"It":26+19+kIt+i0}
     codes=dict(zip(constants,atoms))
     cost.update({name:19+v for name,v in codes.items()})
     total=sum(freq[k]*cost[k] for k in freq)
     opts.append((total,(perm,side,w,kB,kD,kIt,b0,d0,i0),codes,cost))
opts.sort(key=lambda z:z[0]);total,cfg,codes,cost=opts[0]
# Ordinary C196 logical row includes initial read5. Outer controls of the
# Counting194 source consist of 40 instructions before AX and 122 after.
old_outer=3443-(3321-40)
# R4 is reduced by 2 on entry. push4 gives h above t, followed by a
# generic composition constructor. If the primary axis is first, its
# increment belongs between t and push4 rather than after push4.
gen=1+26+cost["C"]+mac["clear4"]+1 # second CD and jump to refill
whole=old_outer+360+total+gen
out={"configurations":len(opts),"row_occurrences":freq,"best":dict(total_emitter=total,configuration=cfg,constants=codes,local_cost=cost,gen_leaves=gen,outer=old_outer,logical_read5=360,whole_source_estimate=whole),"five_cheapest":[(v,c) for v,c,_,_ in opts[:5]],"macros":mac,"scope":"exact additive leaf count of macro expressions and proposed positive-mode extension, before physical layout; reference outer code counts its existing SWAP primitive"}
(here/"counting-transfer.json").write_text(json.dumps(out,indent=2)+"\n");print(out["best"])
