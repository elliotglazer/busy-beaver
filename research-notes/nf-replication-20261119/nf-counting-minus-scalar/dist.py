import json,sys,itertools,subprocess
from pathlib import Path
exec((Path(__file__).resolve().parent/"neutral.py").read_text().split("best=999")[0])
from cut import register_program
rowgraph=register_program(src)
keys=[src[i][0] for i in [743,744,745]]+roots
assert all(src[i][1:]==["CI",1] for i in [743,744,745])
best=189;results=[]
for ops in sorted(set(itertools.permutations("III--"))|set(itertools.permutations("IIIID"))):
 n=0;good=True
 for op in ops:
  n+=(op=="I")-(op=="D")
  if n<0:good=False
 if not good:continue
 mid=[[p,"CI" if op=="I" else "CD",1] for p,op in zip(keys,ops) if op!="-"]
 physical=src[:743]+mid+src[836:]
 tr={}
 for p,k,x in physical:
  g=tr
  for b in p[:-1]:g=g.setdefault(b,{})
  g[p[-1]]=(k,x)
 def walk(node,p=""):
  if isinstance(node,tuple):yield [p,*node];return
  if len(node)==1:yield from walk(next(iter(node.values())),p);return
  for b in "01":yield from walk(node[b],p+b)
 rows=list(walk(tr))
 try:gr=register_program(rows)
 except IndexError:continue
 delta=93-len(mid)
 def move(i):
  if i==743:return i
  if i>=836:return i-delta
  assert i<743
  return i
 valid=True
 for i in [*range(743),*range(836,len(src))]:
  op,x,arcs=rowgraph[i]
  if gr[move(i)]!=(op,x,tuple(move(z) for z in arcs)) or op=="CD" and src[i][0][-1]!=rows[move(i)][0][-1]:valid=False;break
 if not valid:continue
 stem="dist"
 (out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:n=int(run("context189",stem).split()[-1]);t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError as ex:print(str(ex)[:100]);continue
 results.append(["".join(ops),n,t]);print(results[-1],flush=True)
 if t<best:
  best=t
  for suf in [".sites.json","-reuse-trimmed.tm"]:(out/(f"dist{best}"+suf)).write_bytes((out/(stem+suf)).read_bytes())
(out/"distribution.json").write_text(json.dumps(results,indent=2))
