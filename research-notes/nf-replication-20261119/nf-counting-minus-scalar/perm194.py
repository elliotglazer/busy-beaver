from pathlib import Path
import itertools,sys,re,json,os,random,subprocess
out=Path(__file__).resolve().parent
exec((out/"neutral.py").read_text().split("best=999")[0])
sys.path.insert(0,str(out.parent/"NF_AxCount_194"));from verify import register_program,local_block
src=json.loads((out/"native-pair189.sites.json").read_bytes());G=register_program(src)
sizes={"push3":26,"push4":26,"push5":26,"eqn":26,"ap":26,"imp":25,"witness":27,"push0":19,"incTop":1}
txt=(out.parent/"NF_AxCount_194/lean/upstream/NumericalEmitterBatch.lean").read_text(encoding="utf8")
tok={int(i):re.findall(r"\.(\w+)",ts) for i,ts in re.findall(r"def tokens(\d+) : List Macro :=\s*\[([^\]]+)\]",txt)}
order=[2,3,9,6,7]
cursor=1165; spans={}; bounds={};slots=[]
for r in order:
 lo=cursor; units=[]
 for m in sum((["imp","incTop","incTop"] if v=="witness" else ["imp","incTop"] if v in ("ap","eqn") else [v] for v in tok[r]),[]):
  e=cursor+sizes[m];p=os.path.commonprefix([src[cursor][0],src[e-1][0]])
  assert all((cursor<=i<e)==v[0].startswith(p) for i,v in enumerate(src)),(r,m,cursor,e,p)
  slots.append(p);units.append([(v[0][len(p):],*v[1:]) for v in src[cursor:e]]);cursor=e
 spans[r]=units;bounds[r]=(lo,cursor)
assert cursor==2783
oldlocal={r:local_block(G,*bounds[r]) for r in order}
best=189;results=[];stats={"examined":0,"geom":0,"graph":0}
perms=sorted(itertools.permutations(order),key=lambda p:(sum(a!=b for a,b in zip(order,p)),p))
for ix,perm in enumerate(perms):
 if list(perm)==order:continue
 stats["examined"]+=1;us=sum((spans[r] for r in perm),[])
 rows=src[:1165]+[[p+s,k,x] for p,unit in zip(slots,us) for s,k,x in unit]+src[2783:]
 if any('000000' in p or k=="CI" and p.endswith("00000") for p,k,x in rows):continue
 stats["geom"]+=1
 try:graph=register_program(rows)
 except IndexError:continue
 if graph[:1165]!=G[:1165] or graph[2783:]!=G[2783:]:continue
 cursor=1165;good=True
 for r in perm:
  lo,hi=bounds[r];e=cursor+hi-lo
  try: block=local_block(graph,cursor,e)
  except ValueError:good=False;break
  if block!=oldlocal[r] or any(G[i][0]=="CD" and src[i][0][-1]!=rows[cursor+i-lo][0][-1] for i in range(lo,hi)):good=False;break
  cursor=e
 if not good:continue
 stats["graph"]+=1;stem="ordperm";(out/(stem+".sites.json")).write_text(json.dumps(rows,separators=(",",":"))+"\n",newline="\n")
 try:n=int(run("context_pack",stem).split()[-1]);t=n if n>205 else int(run("donor_trim",stem,stem+"-reuse").split()[-1])
 except ValueError:continue
 results.append([perm,n,t]);print(results[-1],flush=True)
 if t<best:
  best=t
  for suf in [".sites.json","-reuse-trimmed.tm"]:(out/(f"ordperm{best}"+suf)).write_bytes((out/(stem+suf)).read_bytes())
 if t<=187:break
(out/"permutations.json").write_text(json.dumps({"stats":stats,"results":results},indent=2))


