"""Price a real min/max equality constructor at every source occurrence."""
from pathlib import Path
import hashlib,json,sys,time,types
OUT=Path(__file__).resolve().parent
REF=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/q-machine/viable-alternative')
sys.path[:0]=[str(REF),str(REF.parent/'full-first-order'),str(REF.parents[1]/'formula-encoding')]
import as_baseline as b
sys.modules['encoding_experiment']=types.SimpleNamespace(s=b.s,sp=b.sp,mac=b.mac,flat=b.pa.flat)
import word_dp
I=b.pa.mac['I'];inc=lambda r:('CI',r);dec=lambda r:('CD',r)
def drain(r,body):return (dec(r),(body,('CC',2)))
# r1=b,r6=a,r7=0. Decrement both, then restore in sorted order.
compare=(dec(1),((dec(6),(inc(7),('CC',3))),inc(1)))
sort=b.sp.serial([compare,drain(6,inc(1)),drain(7,(inc(6),inc(1)))])
assert b.s.boundary(sort)==(0,0,False)
mac=dict(b.mac)
mac['E']=b.sp.serial([I[0],sort,I[1],inc(1),inc(1),inc(1)])
assert b.s.boundary(mac['E'])==(0,0,False)
def execute(tree,registers,limit=2000000):
 root=(tree,('CH',None));rows=b.s.sites(root);cfg=b.s.graph_intervals(rows)
 assert cfg==b.s.graph_arithmetic(rows)[0]
 regs=list(registers);pc=0
 for steps in range(limit):
  _,op,arg=rows[pc];dest=cfg[pc][1]
  if op=='CH':return regs,steps
  if op=='CI':regs[arg]+=1;pc=dest[0]
  elif op=='CD':
   if regs[arg]:regs[arg]-=1;pc=dest[1]
   else:pc=dest[0]
  else:pc=dest[0]
 raise AssertionError(('source step bound',registers))
pair=lambda a,c:(a+c)*(a+c+1)//2+c
checks=0;maxsteps=0
for a in range(9):
 for c in range(9):
  for tail in (0,1,3):
   regs=[17,c,pair(a,tail),23,29,31,0,0,37]
   got,n=execute(mac['E'],regs)
   want=list(regs);want[1]=4*pair(min(a,c),max(a,c))+3;want[2]=tail
   assert got==want,(a,c,tail,got,want)
   maxsteps=max(maxsteps,n);checks+=1
forms=b.pa.parse(b.pa.tree,503,2258)[0]
z=b.E('a','b');u=b.R('a','b');X=b.R(z,u);Y=b.R('a',u)
point=b.E(u,'b')
theory=b.Ex(z,b.Q(u,b.And(b.I(b.I(Y,point),X),b.I(X,b.I(Y,point)))))
bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
forms.append((bundle,2258,3658))
replacements={};tokens_by_span={}
for f,lo,hi in forms:
 tokens=list(b.pa.postfix(f));tokens_by_span[lo,hi]=tokens
 replacements[lo,hi]=b.balanced([mac[t]for t in tokens])
rawtree=b.sp.apply_closed_splices(b.pa.tree,replacements)
canonical=b.sp.apply_closed_splices(b.pa.tree,{span:b.sp.serial([mac[t]for t in tokens])for span,tokens in tokens_by_span.items()})
tree=rawtree;word_dp.e.mac=mac;shift=0;spans=[];start=time.monotonic()
for f,lo,hi in forms:
 tokens=tokens_by_span[lo,hi];newlo=lo+shift;newlen=b.sp.size(replacements[lo,hi]);newhi=newlo+newlen
 tree=word_dp.optimize(tree,newlo,newhi,tokens,width=1,zero_bound=6)
 spans.append({'old':[lo,hi],'new':[newlo,newhi],'E_calls':tokens.count('E'),'tokens':tokens})
 shift+=newlen-(hi-lo)
rows=b.s.sites(tree);cfg=b.s.graph_intervals(rows)
assert b.pa.flat(tree)==b.pa.flat(canonical)
assert cfg==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
oldcfg=b.s.graph_intervals(b.pa.rows);outside=0
for i in list(range(503))+list(range(3658,len(b.pa.rows))):
 j=i if i<503 else i+shift
 def mp(k):return k if k<503 else k+shift if k>=3658 else 503
 assert rows[j][1:]==b.pa.rows[i][1:]
 assert cfg[j][0]==oldcfg[i][0] and cfg[j][1]==[mp(k)for k in oldcfg[i][1]]
 outside+=1
raw=b.s.compact(rows);(OUT/'symmetric-e-minmax.sites.json').write_bytes(raw)
receipt={'status':'COMPLETE_MINMAX_E_SOURCE_COST_PROBE','source_sha256':hashlib.sha256(raw).hexdigest(),
 'metrics':b.s.metrics(tree),'constructor_metrics':b.s.metrics(mac['E']),
 'sorting_metrics':b.s.metrics(sort),'constructor_formula':'4*Cantor(min(a,b),max(a,b))+3',
 'constructor_checks':checks,'max_source_steps_in_checks':maxsteps,
 'all_constructor_occurrences':sum(x['E_calls']for x in spans),'spans':spans,
 'unchanged_outside_instructions_and_CFG':outside,'source_optimizer_seconds':time.monotonic()-start,
 'full_runtime_verification':False,'ordinary_Q_B_literal_halting_iff':False}
(OUT/'symmetric-e-minmax-price.json').write_text(json.dumps(receipt,indent=2)+'\n')
(OUT/'symmetric-e-constructor.sites.json').write_bytes(b.s.compact(b.s.sites(mac['E'])))
print(json.dumps({k:v for k,v in receipt.items() if k!='spans'}),flush=True)
