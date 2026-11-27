"""Reuse one exact runtime helper and pack disjoint initializer read symbols.
All changes to the old runtime must lie outside source-read and box contracts.
The complete resulting table is replayed independently after this finite check.
"""
from pathlib import Path
import json,hashlib
from blank_initializer import read_table
P=Path(__file__).parent;D=P/'pra327-counter-start';O=P/'pra322-packed-start'
assert not O.exists()
K=read_table(P/'pa-cd2safe-allocated100/repaired.native.tm');T=read_table(D/'machine.native.tm')
I=json.loads((D/'initializer.json').read_text());R=json.loads((P/'pra328-counter-start/runtime64.json').read_text())
B=json.loads((P.parent/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
protected={tuple(x)for x in R['coverage']['read_rows']}|{(x['q'],x['read'])for x in B['rows']}
assert set(K)-protected=={(46,0),(104,1)}
ks={q for q,b in K};root=84;halt=254;desired=set(I['one_cells'])
padding=I['last_initializer_row'][0]
# Exact helper1 scans to the same root frame. Its internal rows stay unchanged.
T={k:(w,d,1 if n==padding else n)for k,(w,d,n)in T.items()if k[0]!=padding}
def run(T,start):
    q=start;head=0;tape=set();reads={};history=[]
    for tick in range(20000):
        if q==root:return q,head,tape,tick,reads,history
        b=int(head in tape);reads.setdefault(q,set()).add(b);history.append((q,b,head))
        w,d,q=T[q,b]
        if w:tape.add(head)
        else:tape.discard(head)
        head+=d
    raise AssertionError('startup limit')
q,h,t,steps,reads,history=run(T,I['native_start']);assert h==0 and t==desired
single0=[q for q,r in reads.items()if q not in ks and r=={0}]
single1=[q for q,r in reads.items()if q not in ks and r=={1}]
rep={q:q for q in reads};rep[single0.pop(0)]=46
for q,p in zip(single1,single0):rep[q]=p
out=dict(K);fresh=set(rep[q]for q in reads if q not in ks)-ks
for q in fresh:
    for b in(0,1):out[q,b]=(0,1,halt)
assigned=set()
for q in reads:
    if q in ks:continue
    for b in reads[q]:
        key=(rep[q],b);assert key not in assigned;assigned.add(key)
        assert key not in protected
        w,d,n=T[q,b];out[key]=(w,d,rep.get(n,n))
start=rep[I['native_start']]
q,h,t,nsteps,nreads,nhistory=run(out,start)
assert h==0 and t==desired and nsteps==steps
assert [(rep.get(q,q),b,h)for q,b,h in history]==nhistory
changes=[{'q':q,'read':b,'old':K[q,b],'new':out[q,b]}for q,b in K if K[q,b]!=out[q,b]]
assert [(x['q'],x['read'])for x in changes]==[(46,0)]
assert all(out[k]==K[k]for k in protected)
qs={q for q,b in out};labels=[start]+sorted(qs-{start});dense={q:i for i,q in enumerate(labels)};dense[halt]=len(labels)
assert len(labels)==322
native=(f'#! start {start}\n'+''.join(f'{q} {b} {w} {"R"if d==1 else"L"} {n}\n'for(q,b),(w,d,n)in sorted(out.items()))).encode()
binary=''.join(f'{dense[q]} {b} {w} {"R"if d==1 else"L"} {dense[n]}\n'for q in labels for b in(0,1)for w,d,n in[out[q,b]]).encode()
sha=lambda b:hashlib.sha256(b).hexdigest()
report=dict(I);report.update(status='PASS_EXACT_PACKED_INITIALIZER',states=len(labels),initializer_states=len(fresh),native_start=start,dense_root=dense[root],dense_halt=len(labels),initialization_steps=steps,input_rows_unchanged=False,runtime_changed_rows=changes,protected_runtime_rows_unchanged=True,symbolic_runtime_protection_receipt_sha256=sha((P/'pra328-counter-start/runtime64.json').read_bytes()),trace_conjugacy=True,initializer_state_map=rep,helper_reuse={'old_initializer':padding,'runtime_entry':1},last_initializer_row=nhistory[-1][:2],dense_sha256=sha(binary),native_sha256=sha(native),scope='Complete blank initialization and exact state-map trace. Full candidate runtime replay required separately.')
O.mkdir();(O/'machine.tm').write_bytes(binary);(O/'machine.native.tm').write_bytes(native);(O/'initializer.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('one_cells','initializer_state_map')},indent=2))
