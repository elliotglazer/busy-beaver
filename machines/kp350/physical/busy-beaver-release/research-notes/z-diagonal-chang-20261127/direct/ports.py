from pathlib import Path
import sys, json, hashlib
from collections import defaultdict, Counter
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"backend"))
from intake import S, D, bind, mapped
table={}
for line in (D/"zf192.tm").read_text().splitlines():
 q,b,w,m,n=line.split();table[int(q),int(b)]=(int(w),-1 if m=="L" else 1,int(n))
paths=[s[0] for s in S["sites"]]
removed=set(S["removed"])
def pieces(lo,hi):
 out=[]
 for p in paths[lo:hi]:
  while p and (not lo or not paths[lo-1].startswith(p[:-1])) and (hi==len(paths) or not paths[hi].startswith(p[:-1])):p=p[:-1]
  if not out or out[-1]!=p:out.append(p)
 return out
def decoder(p):
 q=157
 for c in p:
  b=int(c=="0");w,m,n=table[q,b]
  if (w,m)!=(b,-1):return None
  q=n
 return q
def norm(i):
 while S["cfg"][i][0]=="jump" and i in removed:
  i=S["cfg"][i][1]
 return i
ports=defaultdict(list)
for k,(op,l,h) in bind.items():
 lo,hi=mapped(l),mapped(h)
 ps=pieces(lo,hi)
 if len(ps)!=1:continue
 p=ps[0];q=decoder(p)
 if q is None:continue
 closed=all(t==hi or lo<=t<hi for i in range(lo,hi) if i not in removed for t in S["cfg"][i][(1 if S["cfg"][i][0]=="jump" else 2):])
 ports[op].append((q,k,lo,hi,p,closed))
if __name__=="__main__":
 print({op:dict(Counter((v[0],v[-1]) for v in vs)) for op,vs in ports.items()})
 print({op:vs[0] for op,vs in ports.items()})
 print("cut",pieces(mapped(bind[164][1]),mapped(bind[304][2])))
