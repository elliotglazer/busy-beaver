from pathlib import Path
import sys,json,itertools,os,re
out=Path(__file__).resolve().parent
exec((out/"neutral.py").read_text().split("best=999")[0])
sys.path.insert(0,str(out.parent/"NF_AxCount_194"));from verify import register_program
src=json.loads((out/"native-pair189.sites.json").read_bytes())
G=register_program(src)
def sliceunit(lo,hi):
 p=os.path.commonprefix([src[lo][0],src[hi-1][0]])
 assert sum(v[0].startswith(p) for v in src)==hi-lo,(lo,hi,p)
 return p,[(s[len(p):],k,x) for s,k,x in src[lo:hi]]
def cat(x,y):
 return [("0"+p,k,n) for p,k,n in x]+[("1"+p,k,n) for p,k,n in y]
def shapes(items):
 if len(items)==1:return items
 return [cat(x,y) for j in range(1,len(items)) for x in shapes(items[:j]) for y in shapes(items[j:])]
zero=sliceunit(724,743)[1]
# All source macros in the last K row and each relevant input position.
m="bbW aXbE".replace(" ","")
lo=2783;K=[]
for t in m:
 n=27 if t=="W" else 26;K.append((lo,lo+n,t));lo+=n
assert lo==2966
# use 25+1 or 25+2 pieces for compound constructors
def micro(lo,hi,t):
 return [(lo,hi,t)] if t not in "WEX" else [(lo,lo+25,"I")]+[(i,i+1,"P") for i in range(lo+25,hi)]
K=[s for l,h,t in K for s in micro(l,h,t)]
units=[sliceunit(l,h) for l,h,t in K]
c=sliceunit(1450+26,1450+52)[1]
I=sliceunit(1450+52,1450+77)[1]; P=[("","CI",1)];ap=cat(I,P)
assert [t for _,_,t in K]==list("bbIPPaIPbIP")
pushb=[(1450+4*26,1450+5*26),(1450+7*26,1450+8*26)]
patch=[(l,h,sliceunit(l,h)[0],zero) for l,h in pushb]
ranges=[(7,8),(8,9)] # insert c,ap after the ap's increment, and after right-hand b
def options(i,j):
 # Append after the lhs, or prepend to the immediately following macro.
 opts=[]
 for k in [i,j]:
  p,u=units[k]
  for z in shapes([u,c,ap] if k==i else [c,ap,u]):opts.append((k,z))
 return opts
best=999;result=[];count=0
for a,b in itertools.product(options(*ranges[0]),options(*ranges[1])):
 if a[0]==b[0]:continue
 changes=list(patch)
 for k,v in [a,b]:
  l,h,_=K[k];changes.append((l,h,units[k][0],v))
 rows=src.copy()
 for l,h,p,u in sorted(changes,reverse=True):rows[l:h]=[[p+s,op,x] for s,op,x in u]
 count+=1
 if any("000000" in p or t=="CI" and p.endswith("00000") for p,t,n in rows):continue
 try:graph=register_program(rows)
 except IndexError:continue
 # Each touched slot consists of complete macros; verify every inserted primitive's local transitions.
 cursor=0;newcursor=0;ok=True
 def canon(part):
  return [(op,n,tuple(i-part[0][3] for i in z)) for op,n,z,_ in part]
 # Build per-macro local reference using pinned, unchanged NumericalEmitter macros.
 # The entire external source, and every unaffected macro exit, must relocate exactly.
 changes=sorted(changes);shifts=[(h,len(u)-(h-l)) for l,h,p,u in changes]
 def rel(i):return i+sum(d for h,d in shifts if i>=h)
 for i,(op,n,succ) in enumerate(G):
  if any(l<=i<h for l,h,_,_ in changes):continue
  if graph[rel(i)]!=(op,n,tuple(rel(j) for j in succ)):ok=False;break
 if not ok:continue
 # Compare sequential evaluation using primitive macro CFGs. Kind/operand metadata also matters.
 def check_micro(newstart,oldstart,l):
  return all((lambda g,o,j:g[0:2]==o[0:2] and tuple(t-newstart for t in g[2])==tuple(t-oldstart for t in o[2]) and (g[0]!="CD" or rows[newstart+j][0][-1]==src[oldstart+j][0][-1]))(graph[newstart+j],G[oldstart+j],j) for j in range(l))
 for l,h,p,u in changes:
  if (l,h) in pushb:seq=[(724,19)]
  else:
   k=next(k for k,(ll,hh,t) in enumerate(K) if l==ll)
   prefix=(l,h-l);v=[(1450+26,26),(1450+52,25),(743,1)]
   k1=k==a[0];ins_after=(k==7 if k1 else k==8)
   seq=[prefix]+v if ins_after else v+[prefix]
  cur=rel(l)
  for orig,n in seq:
   if not check_micro(cur,orig,n):ok=False
   cur+=n
 if not ok:continue
 stem="sat";(out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:n=int(run("context_pack",stem).split()[-1]);t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError:continue
 result.append([count,n,t]);print(result[-1],flush=True)
 if t<best:
  best=t
  for s in [".sites.json","-reuse-trimmed.tm"]:(out/(f"sat{best}"+s)).write_bytes((out/(stem+s)).read_bytes())
(out/"sat-layout.json").write_text(json.dumps({"tried":count,"priced":result},indent=2))
