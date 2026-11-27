"""Finite all-tape local convergence for every PA196 noncanonical leaf action."""
from pathlib import Path
import itertools,json,hashlib
from collections import defaultdict
import pa_context as e
HERE=Path(__file__).parent
acts=defaultdict(set)
for q,ns in e.groups.items():
 for n in ns:
  for bit,ch in enumerate(n):
   if e.s.leaf(ch):acts[ch,bit].add(e.T[q,bit])
controls={('CC',1):(0,-1,1),('CC',2):(0,-1,16),('CC',3):(0,-1,42),('CB',1):(0,-1,302)}
def trace(q,suffix,bit,action=None,limit=80):
 tape={i-len(suffix):int(c)for i,c in enumerate(suffix)};tape[0]=bit;h=0;rows=[];out=[]
 for step in range(limit+1):
  out.append(((q,h,tuple(sorted(tape.items()))),list(rows)))
  if h not in tape or(q!=-99 and(q,tape[h])not in e.T):break
  key=(q,tape[h]);w,d,q=action if q==-99 else e.T[key]
  rows.append(list(key)+[w,d,q]);tape[h]=w;h+=d
 return out
def match(q,suffix,bit,action):
 old=trace(q,suffix,bit);new=trace(-99,suffix,bit,action);oc={c:(i,r)for i,(c,r)in enumerate(old)if i>0}
 for j,(c,nr)in enumerate(new):
  if j and c in oc:
   i,orr=oc[c];return {'old_steps':i,'canonical_steps':j,'old_rows':orr,'canonical_rows':nr,'meeting_state':c[0],'meeting_head':c[1]}
 return None
out=[]
for q,ns in sorted(e.groups.items()):
 done=set()
 for n in ns:
  for bit,ch in enumerate(n):
   if not e.s.leaf(ch)or(bit,ch)in done:continue
   done.add((bit,ch));cans=[controls[ch]]if ch in controls else sorted(x for x in acts[ch,bit]if x[:2]==(bit,1))
   if e.T[q,bit]in cans:continue
   for action in cans:
    guards=[];cases=[]
    for length in range(7):
     for xs in itertools.product('01',repeat=length):
      su=''.join(xs)
      if any(su.endswith(g)for g in guards):continue
      z=match(q,su,bit,action)
      if z is not None:guards.append(su);cases.append({'suffix':su,**z})
    ps=[p for p in e.paths[q]if e.s.subtree(e.tree,p)[bit]==ch]
    missing=[p for p in ps if not any(('1'+p).endswith(g)for g in guards)]
    protected=sorted({tuple(row[:2])for c in cases for row in c['old_rows'][1:]+c['canonical_rows'][1:]})
    r={'state':q,'read':bit,'opcode':ch,'old_action':e.T[q,bit],'canonical_action':action,'sufficient_suffixes':guards,'source_occurrences':len(ps),'uncovered_source_prefixes':missing,'protected_detour_rows':protected,'cases':cases}
    out.append(r);print(q,bit,ch,'guard',guards,'uncovered',len(missing),flush=True)
result={'scope':'All-tape local convergence only; outside the finite displayed suffix/current-bit word is arbitrary. Canonical primitive runtime remains a separate premise. Missing cases are uncertified, not counterexamples.','table_sha256':hashlib.sha256(e.b.table_bytes(e.T,start=74)).hexdigest(),'records':out}
(HERE/'pa196-all-leaf-guards.json').write_text(json.dumps(result,indent=2)+'\n')
