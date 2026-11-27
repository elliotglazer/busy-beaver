from pathlib import Path
import json,sys,itertools,subprocess,random,collections
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent/"NF_AxCount_194"))
from verify import register_program
exec((out/"neutral.py").read_text().split("best=999")[0])
base=json.loads((out/"native-pair189.sites.json").read_bytes());G=register_program(base)
hot=[745,746,747,748,2782,2783,2784]
rng=random.Random(187092)
def variants(rows):
 tr={}
 for p,k,x in rows:
  g=tr
  for b in p[:-1]:g=g.setdefault(b,{})
  g[p[-1]]=(k,x)
 def flat(t,p=""):
  if isinstance(t,tuple):yield [p,*t];return
  for b in "01":yield from flat(t[b],p+b)
 def at(p):
  g=tr
  for b in p:g=g[b]
  return g
 paths=sorted({rows[i][0][:j] for i in hot for j in range(5,len(rows[i][0]))})
 rng.shuffle(paths)
 for p in paths:
  g=at(p);par=at(p[:-1])
  for b in "01":
   if not isinstance(g[b],dict):continue
   if b=="0":a,bb,c=g["0"]["0"],g["0"]["1"],g["1"];rep={"0":a,"1":{"0":bb,"1":c}}
   else:a,bb,c=g["0"],g["1"]["0"],g["1"]["1"];rep={"0":{"0":a,"1":bb},"1":c}
   par[p[-1]]=rep; new=list(flat(tr));par[p[-1]]=g
   yield new,(p,b)
def repair(rows):
 ends={}
 for i,(p,k,x) in enumerate(rows):
  for j in range(len(p)+1):
   s=p[:j];ends[s]=(ends.get(s,(i,0))[0],i+1)
 for i,(p,k,x) in enumerate(rows):
  if k=="CD" and p[-1]!=base[i][0][-1]:return False
  if k not in ("CB","CC"):continue
  if p==base[i][0]:continue
  bit="0" if k=="CB" else "1"
  opts=[ends[p[:j]][bit=="0"]%len(rows) for j in reversed(range(len(p))) if p[j]==bit]
  if G[i][2][0] not in opts:return False
  if x>len(opts) or opts[x-1]!=G[i][2][0]:rows[i][2]=opts.index(G[i][2][0])+1
 try:return register_program(rows)==G
 except IndexError:return False
import hashlib
todo=collections.deque([(base,[])]);seen=set();results=[];best=189;exam=0
previous=json.loads((out/"ordinary-rotations.json").read_bytes()); skipped={str(k) for k,_,_ in previous["results"]}
while todo and len(results)<109 and best>187:
 rows,h=todo.popleft()
 for new,q in variants(rows):
  if any("000000" in p or k=="CI" and p.endswith("00000") for p,k,x in new):continue
  key=hashlib.sha256(" ".join(r[0] for r in new).encode()).digest()
  if key in seen:continue
  seen.add(key);exam+=1
  if not repair(new):continue
  if len(h)<2:todo.append((new,h+[q]))
  if str([list(z) for z in h+[q]]) in skipped:continue
  stem="safeord";(out/(stem+".sites.json")).write_text(json.dumps(new,separators=(",",":"))+"\n",newline="\n")
  try:
   n=int(run("contextord",stem).split()[-1]);t=n
   if n<=192:t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
  except ValueError as ex:print(str(ex)[:180],flush=True);continue
  results.append([h+[q],n,t])
  if t<best:
   best=t
   for suff in [".sites.json","-reuse-trimmed.tm"]:(out/(f"ordinary-rotation{best}"+suff)).write_bytes((out/(stem+suff)).read_bytes())
  if len(results)%20==0 or t<189:
   print(len(results),best,exam,flush=True)
   (out/"ordinary-safe-extra.json").write_text(json.dumps({"examined":exam,"best":best,"results":results},indent=2))
  if len(results)>=109 or best<=187:break
(out/"ordinary-safe-extra.json").write_text(json.dumps({"examined":exam,"best":best,"results":results},indent=2))

