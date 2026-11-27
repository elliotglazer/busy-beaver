from pathlib import Path
import sys,itertools,json
out=Path(__file__).resolve().parent
exec((out/"neutral.py").read_text().split("best=999")[0])
exec((out/"jointpad.py").read_text().split("def contract(physical):")[1].split("best=189;")[0].join(["def contract(physical):",""]))
from cut import register_program
G=register_program(src)
ranges=[range(724,743),range(743,744),range(744,745),range(745,746),range(746,765),range(765,791),range(791,810),range(810,836)]
best=189;results=[]
from bisect import bisect_left
for ix in itertools.combinations(range(8),4):
 if "".join("ZPPPZXZX"[i] for i in ix)!="ZPZX":continue
 ids=list(range(724))+[j for i in ix for j in ranges[i]]+list(range(836,len(src)))
 rows=contract([src[i] for i in ids])
 print(ix,"geom",sum('000000' in p or k=="CI" and p.endswith("00000") for p,k,x in rows))
 try:gr=register_program(rows)
 except IndexError:continue
 if any(gr[j]!=(G[i][0],G[i][1],tuple(bisect_left(ids,z) for z in G[i][2])) or G[i][0]=="CD" and src[i][0][-1]!=rows[j][0][-1] for j,i in enumerate(ids)):print("bad graph");continue
 stem="zpzx";(out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:n=int(run("context189",stem).split()[-1]); t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError: continue
 results.append([ix,n,t]);print(results[-1],flush=True)
 if t<best:
  best=t
  for suf in [".sites.json","-reuse-trimmed.tm"]:(out/(f"zpzx{best}"+suf)).write_bytes((out/(stem+suf)).read_bytes())
(out/"zpzx.json").write_text(json.dumps(results,indent=2))

