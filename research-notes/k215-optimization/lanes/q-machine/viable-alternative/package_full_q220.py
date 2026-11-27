"""Package the measured full-Q CADJ220 candidate; no proof-status promotion."""
from pathlib import Path
import json,hashlib,datetime
H=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
A=H/'allocation-q221-width3';P=H/'q-full220';P.mkdir(exist_ok=True)
source=H/'q221-width3.sites.json';native=A/'candidate.native.tm'
assert sha(source)=='50c8cbba4676fb1103837c34539573e8bc5ffd3c13239dabcf17118f2211306d'
assert sha(native)=='19cbdf7ef574c2a6d4100e8a9c007e95e9b59026f4f3cb16dea445f874542d2d'
T={}
for line in native.read_text().splitlines():
 if line.startswith('#'):continue
 q,b,v,d,r=line.split();T[int(q),int(b)]=int(v),d,int(r)
states=sorted({q for q,b in T});assert len(states)==220 and len(T)==440 and 254 not in states
order=[74]+[q for q in states if q!=74];mp={q:i for i,q in enumerate(order)};mp[254]=220
reach={74};todo=[74]
while todo:
 q=todo.pop()
 for b in (0,1):
  r=T[q,b][2]
  if r!=254 and r not in reach:reach.add(r);todo.append(r)
assert reach==set(states)
dense=''.join(f'{mp[q]} {b} {v} {d} {mp[r]}\n'for q in order for b in(0,1)for v,d,r in[T[q,b]])
(P/'machine.native.tm').write_bytes(native.read_bytes());(P/'machine.tm').write_text(dense,newline='\n');(P/'source.sites.json').write_bytes(source.read_bytes());(P/'startup.json').write_bytes((A/'startup.json').read_bytes())
cal=(H/'q-full222/calibration.txt').read_text().replace('Q222','Q220').replace('The theory axiom is complemented adjunction:', 'The theory axiom remains complemented adjunction:').replace('Its bound labels are the distinct computed fresh labels R(x,y), E(x,y).', 'Its existential witness label is E(x,y), and its inner universal label is R(x,y). Both are fresh: for p=Cantor(x,y), p>=x,y, so 4p+1 and4p+3 exceed both inputs; their residues differ modulo4. Swapping these two labels in the entire theory formula is therefore alpha-renaming. The truth/false encodings and every logical head are unchanged.').replace('202 DAG nodes, 4710','199 DAG nodes, 4702').replace('source-price script','fresh-binder source-price script').replace('The old price receipt says conditional because it predates the subsequently reviewed comparison; the new comparison and its source SHA are now pinned here.','The original CADJ price and interpretation refer to the earlier fresh-label ordering. The binder-pair receipt pins this exact alpha-renamed formula and verifies all outside instructions/control edges.').replace('222 reachable working states, 444 rows; all6117','220 reachable working states, 440 rows; all6109').replace('halt222','halt220').replace('remains27','remains25')
cal += '\nCompared with Q221, only the binary grouping of the exact same primitive instruction word changes. The complete CFG also agrees. The bounded width-three sharing receipt pins this identity.\n'
(P/'calibration.txt').write_text(cal,encoding='utf-8')
old=json.loads((H/'q-full222/artifact.json').read_text());paths=[]
for f in old['files']:
 p=Path(f['path'])
 if p.parent==H/'allocation-cadj' or p.name in ['calibration.txt','check_cadj_startup.py']:continue
 paths.append(p)
paths += [A/x for x in ['allocation.json','prefix-map.json','runtime.json','startup.json']]
paths += [H/'price_cadj_binders.py',H/'cadj-binder-pairs-price.json',H/'check_q220_startup.py',H/'price_q221_width.py',H/'q221-width-price.json',P/'calibration.txt',Path(__file__).resolve()]
runtime=json.loads((A/'runtime.json').read_text());startup=json.loads((A/'startup.json').read_text());alloc=json.loads((A/'allocation.json').read_text())
assert runtime['status']=='PASS'and runtime['cases_checked']==runtime['expected_cases']==6109
assert startup['status']=='PASS_FRESH_FULL_Q_STARTUP'and startup['steps']==128704
for r in [runtime,startup]:assert r['source_sha256']==sha(source)and r['table_sha256']==sha(native)
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'RESEARCH_FULL_FOL_Q_SOURCE_RUNTIME_STARTUP_PASS','states':220,'rows':440,'reachable_states':220,'source_sha256':sha(source),'native_sha256':sha(native),'dense_sha256':sha(P/'machine.tm'),'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':220,'source_metrics':alloc['metrics'],'runtime_cases':6109,'startup_steps':128704,'stack_heads':9,'kernel_theorem':False,'PA_internal':False,'weak_base_independence':False,'files':[{'path':str(p),'bytes':p.stat().st_size,'sha256':sha(p)}for p in paths]}
(P/'artifact.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'package':str(P),'artifact_sha256':sha(P/'artifact.json'),'dense_sha256':r['dense_sha256']}))
