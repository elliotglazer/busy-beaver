import json,itertools,subprocess,sys
from pathlib import Path
out=Path(__file__).resolve().parent
src=json.loads((out/"cut.sites.json").read_bytes())
def run(script,*args):
 p=subprocess.run([sys.executable,"-B",str(out/(script+".py")),*args],capture_output=True,text=True)
 if p.returncode:raise ValueError(p.stderr)
 return p.stdout
starts=[746,791]; ends=[791,836]
roots=["1010100100011100","101010010001110100"]
best=999;receipt=[]
for modes in itertools.product(range(4),repeat=2):
 chunks=[]
 for s,e,p,mode in zip(starts,ends,roots,modes):
  group=src[s:e]
  # All paths in the leftmost chain from the root to the first leaf are zero-edges. 
  d=len(group[0][0])-len(p)
  depth=[0,1,2,d][mode]
  pp=p+"0"*depth
  chunks.append([[pp,"CB",depth+1]]+[r for r in group if not r[0].startswith(pp)])
 rows=src[:746]+chunks[0]+chunks[1]+src[836:]
 ids={p:i for i,(p,k,x) in enumerate(rows)}
 # At depth 0 CB 1 skips both siblings of its parent, not only the changed subtree.
 # Use target calculation for CB; choose only the branch targeting end of this particular subblock.
 def successors(i):
  p=rows[i][0]; return [next((j for j in range(i+1,len(rows)) if not rows[j][0].startswith(p[:l])),0) for l in reversed(range(len(p))) if p[l]=="0"]
 positions=[746,746+len(chunks[0]),746+len(chunks[0])+len(chunks[1])]
 valid=True
 for i,z in zip(positions,positions[1:]):
  opts=successors(i)
  if z not in opts:valid=False;break
  rows[i][2]=opts.index(z)+1
 if not valid:continue
 stem="neutral"
 (out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:
  n=int(run("context_pack",stem).split()[-1]);t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError as ex:
  print(modes,str(ex)[:180]);continue
 receipt.append([modes,len(rows),n,t]);print(receipt[-1],flush=True)
 if t<best:
  best=t
  for suff in [".sites.json","-reuse-trimmed.tm"]:(out/(f"native-pad{best}"+suff)).write_bytes((out/(stem+suff)).read_bytes())
(out/"ordinary-neutral.json").write_text(json.dumps(receipt,indent=2))
