import sys,itertools,json
from pathlib import Path
from collections import defaultdict
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import pa_context as e
s=e.s
acts=defaultdict(set)
for q,ns in e.groups.items():
 for n in ns:
  for bit,ch in enumerate(n):
   if s.leaf(ch):acts[ch,bit].add(e.T[q,bit])
controls={('CC',1):(0,-1,1),('CC',2):(0,-1,16),('CB',1):(0,-1,302)}

def trace(q,suffix,bit,action=None,limit=50):
 tape={i-len(suffix):int(c)for i,c in enumerate(suffix)};tape[0]=bit;h=0
 for step in range(limit+1):
  yield (q,h,tuple(sorted(tape.items()))),step
  if h not in tape or (q!=-99 and (q,tape[h]) not in e.T):return
  w,d,q=action if q==-99 else e.T[q,tape[h]]
  tape[h]=w;h+=d

def match(q,suffix,bit,action):
 old={c:t for c,t in trace(q,suffix,bit) if t>0}
 for c,t in trace(-99,suffix,bit,action):
  if t>0 and c in old:return [old[c],t,list(c[:2])]
 return None

out=[]
for q,ns in sorted(e.groups.items()):
 if len(ns)<2:continue
 done=set()
 for n in ns:
  for bit,ch in enumerate(n):
   if not s.leaf(ch) or (bit,ch)in done:continue
   done.add((bit,ch))
   cas=[controls[ch]] if ch in controls else [x for x in acts[ch,bit] if x[:2]==(bit,1)]
   for action in cas:
    if action==e.T[q,bit]:continue
    passing=[];cert={}
    for p in itertools.product('01',repeat=5):
     su=''.join(p);z=match(q,su,bit,action)
     if z is not None:passing.append(su);cert[su]=z
    if passing:
     # list the shortest suffix cylinders wholly covered by finite-word proofs
     guards=[]
     for k in range(0,6):
      for z in itertools.product('01',repeat=k):
       pat=''.join(z)
       if any(pat.endswith(g)for g in guards):continue
       ws=[w for w in passing if w.endswith(pat)]
       if len(ws)==2**(5-k):guards.append(pat)
     r={'state':q,'read':bit,'opcode':ch,'old_action':e.T[q,bit],'canonical_action':action,'sufficient_suffixes':guards,'cases':cert,'scope':'Exact whole-tape convergence of entry transitions; canonical primitive contract remains its own required premise.'}
     out.append(r);print(q,bit,ch,'=>',action,'guards',guards,'maxsteps',max(z[0]for z in cert.values()),max(z[1]for z in cert.values()))
(HERE/'pa196-leaf-entry-blocks.json').write_text(json.dumps(out,indent=2)+'\n')
