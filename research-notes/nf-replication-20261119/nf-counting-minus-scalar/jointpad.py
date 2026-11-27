from pathlib import Path
import sys,json,itertools,subprocess
out=Path(__file__).resolve().parent
exec((out/"neutral.py").read_text().split("best=999")[0])
orig=json.loads((out.parent/"NF_AxCount_194/source.sites.json").read_bytes())
interval={}
for i,(p,k,x) in enumerate(orig):
 for j in range(len(p)+1):
  v=p[:j];interval[v]=(interval.get(v,(i,0))[0],i+1)
sr=[p for p,(a,b) in interval.items() if 2871<=a<b<=3138 and not (2871<=interval[p[:-1]][0]<interval[p[:-1]][1]<=3138)]
print([(v,interval[v]) for v in sr],flush=True)
from cut import register_program
parent=register_program(orig)
def contract(physical):
 tr={}
 for p,k,x in physical:
  g=tr
  for b in p[:-1]:g=g.setdefault(b,{})
  g[p[-1]]=(k,x)
 def walk(node,p=""):
  if isinstance(node,tuple):yield [p,*node];return
  if len(node)==1:yield from walk(next(iter(node.values())),p);return
  for b in "01":yield from walk(node[b],p+b)
 return list(walk(tr))
best=189;results=[]
for (a,b),r in itertools.product(itertools.combinations(range(len(sr)),2),[1,4,6,7]):
 pad=[[sr[a],"CI",r],[sr[b],"CD",r]]
 mid=[[roots[0],"CI",1],[roots[1],"CD",1]]
 rows=contract(orig[:746]+mid+orig[836:2871]+pad+orig[3138:])
 try:pg=register_program(rows)
 except IndexError:continue
 def move(i):
  if i<=746:return i
  if 836<=i<=2871:return i-88
  if i>=3138:return i-353
  raise ValueError(i)
 ok=True
 for i in [*range(746),*range(836,2871),*range(3138,len(orig))]:
  op,x,arcs=parent[i];j=move(i)
  if pg[j]!=(op,x,tuple(map(move,arcs))) or op=="CD" and orig[i][0][-1]!=rows[j][0][-1]:ok=False;break
 if not ok:continue
 stem="jointpad"
 (out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:n=int(run("context_pack",stem).split()[-1]); t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError as ex: print(str(ex)[:150]);continue
 results.append([a,b,r,n,t]);print(results[-1],flush=True)
 if t<best:
  best=t
  for suf in [".sites.json","-reuse-trimmed.tm"]:(out/(f"jointpad{best}"+suf)).write_bytes((out/(stem+suf)).read_bytes())
(out/"jointpad.json").write_text(json.dumps(results,indent=2))
