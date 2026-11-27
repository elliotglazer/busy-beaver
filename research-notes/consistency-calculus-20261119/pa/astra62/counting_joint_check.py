from pathlib import Path
import json,sys,hashlib,runpy
here=Path(__file__).resolve().parent;nf=here.parents[2]/"nf-replication-20261119"
sys.path.insert(0,str(nf/"NF_AxCount_194"));from verify import register_program
sys.path.insert(0,str(nf));import phase_search as ph
def load(stem):return json.loads((here/(stem+".sites.json")).read_bytes())
a=load("pa-counting-joint");b=load("pa-counting-joint-shared");ga=register_program(a);gb=register_program(b)
assert ga==gb and all(k!="CD" or x[-1]==y[-1] for (x,k,n),(y,l,m) in zip(a,b))
ctx=runpy.run_path(str(here/"counting_joint_shared.py")); tr=ctx["result"]; flatten=ctx["flatten"];mac=ctx["mac"];isleaf=ctx["isleaf"]
def sub(t,w,p=""):
 if t==w:yield p
 if not isleaf(t):
  yield from sub(t[0],w,p+"0");yield from sub(t[1],w,p+"1")
def prim(p):
 return next(i for i,(v,k,x) in enumerate(b) if v.startswith(p))
def after(p):return max(i for i,(v,k,x) in enumerate(b) if v.startswith(p))+1
paths={k:next(sub(tr,mac[k])) for k in ["compare","restore","choose"]}
def run(pc,regs,stop):
 regs=regs[:]
 for ticks in range(150001):
  if pc in stop:return pc,regs,ticks
  op,r,jump=gb[pc]
  if op=="CI":regs[r]+=1;pc=jump[0]
  elif op=="CD":
   if regs[r]==0:
    if b[pc][0].endswith("1"):return -1,regs,ticks+1
    pc=jump[0]
   else:regs[r]-=1;pc=jump[1]
  else:pc=jump[0]
 raise ValueError(("cap",pc,regs))
comp=prim(paths["compare"]);choice=prim(paths["choose"])
arg=prim(paths["choose"]+"010");fun=prim(paths["choose"]+"1")
assert after(paths["compare"])==prim(paths["restore"]) and after(paths["restore"])==choice
cases=0
for x in range(16):
 for y in range(16):
  regs=[13,17,29,31,x,y,0,0,37]
  pc,rs,_=run(comp,regs,{choice})
  assert rs==regs[:7]+[int(x>y),37]
  pc,rs,_=run(choice,rs,{arg,fun})
  assert pc==(arg if x>y else fun) and rs==regs
  cases+=1
def cn(x,y):return (x+y)*(x+y+1)//2+y
mode=prim("1100");gen=0;modes=0;peak=0
for t in range(7):
 for h in range(7):
  for cache in (0,3,5):
   reg=[7,t,cn(2,1),0,h+2,cache,0,0,11]
   p,rs,steps=run(mode,reg,{0})
   assert rs==[7,5*cn(t,h+1)+1,cn(2,1),0,0,cache,0,0,11],(reg,rs)
   gen+=1;peak=max(peak,steps)
for d in (0,1):
 for cache in (0,2,3,4):
  reg=[7,9,cn(2,1),0,d,cache,0,0,11]
  p,rs,_=run(mode,reg,{0})
  if cache==3:assert p==-1
  elif not d:assert rs==[7,9,1,0,0,2,0,0,11]
  else:assert rs==[7,cache,cn(2,1),0,0,9,0,0,11]
  modes+=1
stem="pa-counting-joint-shared-reuse-trimmed"
names,ids,T=ph.load_table(here/(stem+".tm"));states=ph.reachable(T,ids["k:64"])
cases_p,counts=ph.make_cases(b,ids,T);assert all(ph.python_check(T,z,512) for z in cases_p)
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
out=dict(states=len(states),table_sha256=h(here/(stem+".tm")),sites_sha256=h(here/"pa-counting-joint-shared.sites.json"),register_graph_equal=True,comparator_reg_cases=cases,gen_reg_cases=gen,old_modes_checked=modes,maximum_gen_register_steps=peak,phase_cases=len(cases_p),phase_categories=counts,conditional_pc=comp,mode_pc=mode,scope="exhaustive finite decoder deck, bounded counter/selector/GEN and unchanged-mode checks; no unbounded physical proof")
(here/"counting-joint-check.json").write_text(json.dumps(out,indent=2)+'\n');print(out)
