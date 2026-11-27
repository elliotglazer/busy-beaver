from pathlib import Path
import sys,json,itertools,os
out=Path(__file__).resolve().parent
exec((out/"neutral.py").read_text().split("best=999")[0])
sys.path.insert(0,str(out.parent/"NF_AxCount_194"))
from verify import register_program
best=189;receipt=[]
for fn in sorted((out.parent/"nf187-source/count-donor").glob("theorem*.sites.json")):
 raw=json.loads(fn.read_bytes());G=register_program(raw)
 ps=[os.path.commonprefix([raw[i][0],raw[i+44][0]]) for i in [746,791]]
 for (s,p) in zip([746,791],ps):assert [i for i,row in enumerate(raw) if row[0].startswith(p)]==list(range(s,s+45))
 for r in (1,6):
  rows=raw[:746]+[[ps[0],"CI",r],[ps[1],"CD",r]]+raw[836:]
  if any('000000' in p or k=="CI" and p.endswith("00000") for p,k,x in rows):continue
  def move(i):
   if i==746 or i<746:return i
   assert i>=836
   return i-88
  try:gr=register_program(rows)
  except IndexError:continue
  assert all(gr[move(i)]==(G[i][0],G[i][1],tuple(move(j) for j in G[i][2])) for i in [*range(746),*range(836,len(raw))])
  assert gr[746]==("CI",r,(747,)) and gr[747][2][1]==748
  stem="combined";(out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
  try:n=int(run("context_pack",stem).split()[-1]);t=int(run("donor_trim",stem,stem+"-reuse").split()[-1])
  except ValueError as ex:print(str(ex)[:120]);continue
  receipt.append([fn.name,r,n,t]); print(receipt[-1],flush=True)
  if t<best:
   best=t
   for suf in [".sites.json","-reuse-trimmed.tm"]:(out/(f"combined{best}"+suf)).write_bytes((out/(stem+suf)).read_bytes())
(out/"combined.json").write_text(json.dumps(receipt,indent=2))
