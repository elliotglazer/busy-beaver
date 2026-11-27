from pathlib import Path
import sys,json
exec((Path(__file__).resolve().parent/"neutral.py").read_text().split("best=999")[0])
best=999;receipt=[]
for x in range(1,9):
 rows=src[:746]+[[roots[0],"CI",x],[roots[1],"CD",x]]+src[836:]
 stem="pair"
 (out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:n=int(run("context189",stem).split()[-1]); t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError as ex:print(str(ex)[:130]);continue
 receipt.append([x,n,t]);print(receipt[-1],flush=True)
 if t<best:
  best=t
  for suff in [".sites.json","-reuse-trimmed.tm"]:(out/(f"donor189-pair{best}"+suff)).write_bytes((out/(stem+suff)).read_bytes())
(out/"donor189-pair.json").write_text(json.dumps(receipt,indent=2))

