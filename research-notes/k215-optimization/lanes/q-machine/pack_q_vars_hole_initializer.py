"""Pack the Q counter initializer without changing any existing runtime row.
Adapted from the PRA lane's checked disjoint-read initializer packing.
"""
from pathlib import Path
import hashlib,json,sys
P=Path(__file__).parent
sys.path.insert(0,str(P.parent/'pra-machine'))
from blank_initializer import read_table
D=P/'q292-vars-gap48-unpacked';O=P/'q287-vars-packed-start'
assert not O.exists()
K=read_table(P/'q-native-vars-allocated/repaired.native.tm')
T=read_table(D/'machine.native.tm');I=json.loads((D/'initializer.json').read_text())
R=json.loads((P/'q-native-vars-allocated/repaired-runtime64.json').read_text())
B=json.loads((P.parent/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
protected={tuple(x) for x in R['coverage']['read_rows']}|{(x['q'],x['read']) for x in B['rows']}
assert (111,0) not in protected
ks={q for q,b in K};root=84;halt=254;desired=set(I['one_cells'])
padding=I['last_initializer_row'][0]
T={key:(w,d,1 if n==padding else n) for key,(w,d,n) in T.items() if key[0]!=padding}

def run(table,start):
 q=start;head=0;tape=set();reads={};history=[]
 for tick in range(20000):
  if q==root:return q,head,tape,tick,reads,history
  bit=int(head in tape);reads.setdefault(q,set()).add(bit);history.append((q,bit,head))
  w,d,q=table[q,bit]
  if w:tape.add(head)
  else:tape.discard(head)
  head+=d
 raise AssertionError('Startup limit exceeded')

q,h,t,steps,reads,history=run(T,I['native_start']);assert h==0 and t==desired
single0=[q for q,r in reads.items() if q not in ks and r=={0}]
single1=[q for q,r in reads.items() if q not in ks and r=={1}]
rep={q:q for q in reads}
for q,p in zip(single1,single0):rep[q]=p
rep[single0[len(single1)]]=111
out=dict(K);fresh={rep[q] for q in reads if q not in ks}-ks
for q in fresh:
 for bit in (0,1):out[q,bit]=(0,1,halt)
assigned=set()
for q in reads:
 if q in ks:continue
 for bit in reads[q]:
  key=rep[q],bit;assert key not in assigned and key not in protected;assigned.add(key)
  w,d,n=T[q,bit];out[key]=(w,d,rep.get(n,n))
start=rep[I['native_start']]
q,h,t,nsteps,nreads,nhistory=run(out,start)
assert h==0 and t==desired and nsteps==steps
assert [(rep.get(q,q),bit,h) for q,bit,h in history]==nhistory
changes=[key for key,value in K.items() if out[key]!=value]
assert changes==[(111,0)]
assert all(out[key]==K[key] for key in protected)
qs={q for q,bit in out};labels=[start]+sorted(qs-{start})
dense={q:i for i,q in enumerate(labels)};dense[halt]=len(labels)
assert len(labels)==287 and len(fresh)==50
native=(f'#! start {start}\n'+''.join(f'{q} {bit} {w} {"R" if d==1 else "L"} {n}\n' for (q,bit),(w,d,n) in sorted(out.items()))).encode()
binary=''.join(f'{dense[q]} {bit} {w} {"R" if d==1 else "L"} {dense[n]}\n' for q in labels for bit in (0,1) for w,d,n in [out[q,bit]]).encode()
sha=lambda data:hashlib.sha256(data).hexdigest()
report=dict(I);report.update(status='PASS_EXACT_PACKED_INITIALIZER',states=len(labels),
 initializer_states=len(fresh),native_start=start,dense_root=dense[root],dense_halt=len(labels),
 initialization_steps=steps,input_rows_unchanged=False,runtime_changed_rows=[{'row':[111,0],'before':K[111,0],'after':out[111,0]}],protected_runtime_rows_unchanged=True,trace_conjugacy=True,
 initializer_state_map=rep,helper_reuse={'old_initializer':padding,'runtime_entry':1},
 last_initializer_row=nhistory[-1][:2],dense_sha256=sha(binary),native_sha256=sha(native),
 scope='Complete blank initialization and exact state-map trace; only the proven unused runtime row111/0 changes. Full runtime replay is recorded separately.')
O.mkdir();(O/'machine.tm').write_bytes(binary);(O/'machine.native.tm').write_bytes(native)
(O/'initializer.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ('status','states','initializer_states','initialization_steps','input_rows_unchanged','dense_sha256')}))
