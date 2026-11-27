from pathlib import Path
import sys,json,hashlib,itertools
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as e

def rename(n,a,b):
 if e.s.leaf(n):return(n[0],b)if n[0]in('CI','CD')and n[1]==a else n
 return tuple(rename(x,a,b)for x in n)
restore=(('CD',7),(('CI',1),('CC',2)))
dup=(e.N['node41'],(restore,(rename(e.N['node46'],1,2),e.N['node16'])))

def run(t,initial,limit=100000):
 rows=e.s.sites((t,('CH',None)));g=e.s.graph_intervals(rows);regs=list(initial);pc=0
 for steps in range(limit):
  _,op,arg=rows[pc];ef,ds=g[pc]
  if op=='CH':return regs,steps
  if op=='CI':regs[arg]+=1;pc=ds[0]
  elif op=='CD':
   if regs[arg]:regs[arg]-=1;pc=ds[1]
   else:pc=ds[0]
  else:pc=ds[0]
 raise ValueError('step bound')

if __name__=='__main__':
 checks=[]
 for t,w in itertools.product(range(12),repeat=2):
  initial=[17,t,w,19,23,29,0,0,31];got,steps=run(dup,initial);push,_=run(e.mac['Z'],initial)
  assert got[1]==t and got[2]==push[2] and all(got[i]==initial[i]for i in (0,3,4,5,6,7,8)),(t,w,got,push)
  checks.append({'t':t,'w':w,'pair':got[2],'steps':steps})
 report={'macro_metrics':e.s.metrics(dup),'boundary':e.s.boundary(dup),'cases':len(checks),'max_steps':max(r['steps']for r in checks),'pair_samples':checks[:15],'contract':'t unchanged; ws becomes same pair as push-zero; all other registers unchanged if tmp6=tmp7=0','universal_proof':False}
 (HERE/'pa-dup-macro.json').write_bytes(e.s.compact(e.s.sites(dup)));(HERE/'pa-dup-contract.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
