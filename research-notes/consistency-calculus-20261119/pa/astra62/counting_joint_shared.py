"""Assemble the complete proposed radix-five 16-row PA search against Counting's source tree."""
import json,re,sys,hashlib,functools,random
from pathlib import Path
here=Path(__file__).resolve().parent
nf=here.parents[2]/"nf-replication-20261119"
up=nf/"NF_AxCount_194/lean/upstream"
old=json.loads((nf/"NF_AxCount_194/source.sites.json").read_bytes())
# Canonicalize symbolic trees as in the static price search, without loading its search.
exec((here/"counting_transfer.py").read_text().split("freq=Counter()")[0])
from collections import Counter
def source_tree(rows):
 tr={}
 for p,k,x in rows:
  s=tr
  for b in p[:-1]:s=s.setdefault(b,{})
  s[p[-1]]=(k,x)
 def freeze(t):return (freeze(t["0"]),freeze(t["1"])) if isinstance(t,dict) else t
 return freeze(tr)
def isleaf(t):return isinstance(t[0],str)
def flatten(t,p=""):
 if isleaf(t):yield [p,*t];return
 yield from flatten(t[0],p+"0");yield from flatten(t[1],p+"1")
def at(t,path):
 for b in path:t=t[int(b)]
 return t
def put(t,path,new):
 if not path:return new
 q=int(path[0]);ss=list(t);ss[q]=put(ss[q],path[1:],new);return tuple(ss)
defs={}
for name,l,r in re.findall(r"def (seq\d+) : Code := \.seq \(([^)]+)\) \(([^)]+)\)",(up/"NumericalEmitterMacros.lean").read_text(encoding="utf8")):
 def node(v):
  if v.startswith("seq"):return defs[v]
  op,n=v[1:].split();return ({"inc":"CI","dec":"CD","br":"CB","cont":"CC"}[op],int(n))
 defs[name]=(node(l),node(r))
def bal(ls):
 if len(ls)==1:return ls[0]
 j=len(ls)//2;return bal(ls[:j]),bal(ls[j:])
P=("CI",1)
mul5=(defs["seq160"],(defs["seq162"],(("CD",7),(bal([P]*5),("CC",2)))))
mac={"I":mul5,"p":P,"Z":defs["seq171"],"a":defs["seq166"],"b":defs["seq121"],"c":defs["seq168"],"read5":defs["seq176"],"read4":defs["seq175"],"clear4":defs["seq224"]}
codes={"F":3,"T":0,"fst":1,"snd":2,"eq":4,"succ":6,"impl":7}
for k,v in codes.items():mac[k]=bal([mac["Z"]]+[P]*v)
def words(t):
 if isinstance(t,str):return [t]
 k=t[0];l=words(t[1])
 if k in ("D","It"):return l+["Z"]+["p"]*(1 if k=="D" else 2)+["I"]+["p"]*4
 r=words(t[2])
 if k=="I":return l+r+["I"]
 return l+r+["p","I"]+["p"]*{"C":1,"J":2,"G":3}[k]
logic=["read5","c","a","I","read4","a","I","a","c","I","b","c","I","I","I"]
# Build comparison and both alternatives. R6 and R7 start/end zero.
compare=(("CD",4),((("CD",5),(("CI",6),("CC",3))),(("CI",4),("CI",7))))
restore=(("CD",6),(("CI",4),(("CI",5),("CC",3))))
def seq_for(items,z):
 @functools.lru_cache(None)
 def go(i,j,zero):
  if i+1==j:
   t=mac[items[i]]
   ok=all("000000" not in "0"*zero+p and not(k=="CI" and ("0"*zero+p).endswith("00000")) for p,k,n in flatten(t))
   return t if ok else None
  if zero>=5:return None
  for k in sorted(range(i+1,j),key=lambda k:abs(2*k-i-j)):
   a=go(i,k,zero+1)
   if a is None:continue
   b=go(k,j,0)
   if b is not None:return (a,b)
  return None
 return go(0,len(items),z)
arg=seq_for(words(("C","c","a"))+words(("C","c","b")),1)
fun=seq_for(words(("C","a","c"))+words(("C","b","c")),0)
assert arg is not None and fun is not None
choose=((("CD",7),(arg,("CB",1))),fun)
mac["compare"]=compare;mac["restore"]=restore;mac["choose"]=choose
special=words(("G","a","b"))+["compare","restore","choose","p","I","p","p","p","I"]
order=[k for k in rows if k not in ("first","composition_left","composition_right")]+["joint","first"]
seq=logic+sum((special if r=="joint" else words(rows[r]) for r in order),[])
print("emitter",sum(len(list(flatten(mac[k]))) for k in seq))
def valid(t,z):
 pref="0"*z
 return all("000000" not in pref+p and not(k=="CI" and (pref+p).endswith("00000")) for p,k,n in flatten(t))
@functools.lru_cache(None)
def arrange(l,r,z,budget):
 if l+1==r:
  t=mac[seq[l]];return t if valid(t,z) and max(len(p) for p,_,_ in flatten(t))<=budget else None
 if z>=5 or budget<1:return None
 mid=(l+r)//2
 # shallow balanced splits first, then all other boundaries; first macro may need a short left spine
 splits=sorted(range(l+1,r),key=lambda j:(abs(2*j-r-l),j))
 for j in splits:
  if (j-l).bit_length()>budget+1 or (r-j).bit_length()>budget+1:continue
  a=arrange(l,j,z+1,budget-1)
  if a is None:continue
  b=arrange(j,r,0,budget-1)
  if b is not None:return a,b
 return None
# Merge recurring chronological macro pairs into a common subtree, provided
# the merged block is legal in a decoder address following at least one 0.
from collections import Counter
serial=0
while True:
 scores=Counter(zip(seq,seq[1:]))
 candidates=[]
 for (l,r),occ in scores.items():
  if occ<2:continue
  subtree=(mac[l],mac[r])
  depth=max(len(p) for p,k,v in flatten(subtree))
  if depth<=20 and valid(subtree,1):candidates.append((occ,-depth,l,r))
 if not candidates:break
 _,_,l,r=max(candidates)
 key=f"shared{serial}";serial+=1;mac[key]=(mac[l],mac[r]);newseq=[];atidx=0
 while atidx<len(seq):
  if seq[atidx:atidx+2]==[l,r]:newseq.append(key);atidx+=2
  else:newseq.append(seq[atidx]);atidx+=1
 seq=newseq
emit=arrange(0,len(seq),1,44)
assert emit is not None,(len(seq),arrange.cache_info())
base=source_tree(old);result=put(base,"101010",emit)
assert len(list(flatten(at(base,"101101"))))==25
result=put(result,"101101",mul5)
# Left branch of the inner SEQ skips GEN and lands at the old push5 when R4=0.
# On success, push4, increment its value once, combine using radix 5, add residue 1,
# clear4 and jump directly to refill. The temporary CB operand is patched below.
gen=bal([mac[k] for k in ["a","p","I","p","clear4"]]+[("CB",999)])
result=put(result,"1101",((("CD",4),gen),defs["seq121"]))
sites=list(flatten(result))
jump=next((p for p,k,n in sites if n==999),None);assert jump
result=put(result,jump,("CB",jump.count("0")));sites=list(flatten(result))
assert len(sites)<6469
def sha(data):return hashlib.sha256(data).hexdigest()
raw=(json.dumps(sites,separators=(",",":"))+"\n").encode();(here/"pa-counting-joint-shared.sites.json").write_bytes(raw)
bad=[(i,p,k) for i,(p,k,n) in enumerate(sites) if "000000" in p or k=="CI" and p.endswith("00000")]
print(len(sites),len(seq),max(len(p) for p,k,x in sites),len(bad),bad[:4],sha(raw))
(here/"counting-joint-shared-assembly.json").write_text(json.dumps({"length":len(sites),"macro_tokens":len(seq),"depth":max(len(p) for p,k,x in sites),"geometry_failures":bad,"row_order":order,"sha256":sha(raw),"jump_to_refill":jump},indent=2))



