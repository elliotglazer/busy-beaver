"""Replay SEFA grammar, unary bank and two independent affine dispatch simulators."""
import sys,hashlib,json,types,importlib.util
from pathlib import Path
from collections import Counter
here=Path(sys.argv[1]); L=Path(sys.argv[2]); donor=Path(sys.argv[3])
sys.dont_write_bytecode=True
def load(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def module(name,path):
 spec=importlib.util.spec_from_file_location(name,path)
 obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj)
 return obj
s=module('source_language',L/'emitter-sharing/source_language.py')
g=module('contracts',L/'k214-lean/Runtime/check_runtime_contracts.py')
sys.modules['baseline']=types.SimpleNamespace()
rt=module('footprint',L/'formula-encoding/pa196-backend/runtime_footprint.py')
T={}
for line in (here/'native.tm').read_text().splitlines():
 q,b,w,d,t=line.split();key=int(q),int(b)
 assert key not in T and int(b) in (0,1) and int(w) in (0,1) and d in ('L','R')
 T[key]=(int(w),d=='R',int(t))
qs=[74]+sorted(set(q for q,b in T)-{74})
n=len(qs);ix={q:i for i,q in enumerate(qs)};assert 254 not in ix;ix[254]=n
assert set(T)=={(q,b) for q in qs for b in (0,1)}
dense=''.join(f'{ix[q]} {b} {w} {"R" if d else "L"} {ix[t]}\n' for q in qs for b in (0,1) for w,d,t in [T[q,b]])
assert dense.encode()==(here/'machine.tm').read_bytes()
assert sum(t==254 for w,d,t in T.values())==1
T2={k:(w,1 if d else -1,t) for k,(w,d,t) in T.items()}
rt.b.T=T2
B=load(donor);rows=load(here/'sites.json')
assert sha(donor)=='b9166cfcf705bef13f60b114a7c503b1920f16bb52d04b64c710ae609bcce80b'
assert [x[1:] for x in B]==[x[1:] for x in rows]
s.tree(rows)
edges=s.graph_intervals(rows);assert edges==s.graph_arithmetic(rows)[0]==s.graph_intervals(B)
assert rows[50]==B[50] and max(len(x[0]) for x in rows)<64
box=load(L/'formula-encoding/pa196-backend/native-box-protected-rows.json')['rows']
for x in box:
 assert T2[x['q'],x['read']]==(x['write'],x['direction'],x['target'])
boot=load(L/'q-machine/pa-q-first-ax-bootstrap.json');h=0;q=74;tape=set()
assert boot['steps']==128704
for _ in range(boot['steps']):
 w,d,q=T2[q,int(h in tape)]
 if w:tape.add(h)
 else:tape.discard(h)
 h+=d
right=list(map(int,rows[50][0]))+[0]*(77-len(rows[50][0]))+[1]
for v in boot['final_frame']['physical_file']:right+=[0]+[1]*(v+1)
expect=set(boot['final_frame']['left'])|{i for i,b in enumerate(right) if b}
assert q==84 and h==-2 and {x-h for x in tape}==expect
def frame(i,extra=0,effect=('none',)):
 bits=rows[i][0]
 right=tuple(g.B(b) for b in bits)+(g.R(0,1,64+extra-len(bits)),g.B(1),g.X(('plain',effect)))
 return 84,False,(g.B(1),),right
records=[];maxima=[0]*13;reads=set()
for i,(_,op,a) in enumerate(rows):
 for zero in ([True,False] if op=='CD' else [None]):
  branch=None if zero is None else (g.PHYS[a],zero)
  effect=(('inc',g.PHYS[a]) if op=='CI' else ('dec',g.PHYS[a]) if zero is False else ('none',))
  extra=int(zero is False)
  dest=-1 if op=='CH' else edges[i][1][extra]
  target=None if op=='CH' else frame(dest,extra,effect)
  state=frame(i);duration=[0]*13;moved=False
  for tick in range(700):
   if moved and (state[0]==254 if target is None else g.match(state,target)):break
   rr=[]
   try:reference,ref_moved=rt.step(state,branch,rr)
   except Exception as ex:raise AssertionError((i,zero,rows[i],B[i],state[0])) from None
   reads.update(rr)
   state,step,vector,_=g.symbolic_step(T,branch,state)
   assert state==reference and step==ref_moved
   moved|=step;duration=[a+b for a,b in zip(duration,vector)]
  else:raise AssertionError((i,zero,state[0],rows[i]))
  assert min(duration)>=0 and duration[1]>0
  if target is None:assert tick==3
  maxima=list(map(max,maxima,duration));records.append([i,zero,dest,tick,duration])
assert len(records)==8566
report={'states':n,'sha256':sha(here/'machine.tm'),'sites_sha256':sha(here/'sites.json'),'source':len(rows),'same_cfg':True,'startup_steps':boot['steps'],'affine_maxima':maxima,'duration_sha256':hashlib.sha256(s.compact(records)).hexdigest(),'symbolic_cases':len(records),'runtime_rows':len(reads),'protected_rows':len(box)}
print(json.dumps(report,indent=2))
