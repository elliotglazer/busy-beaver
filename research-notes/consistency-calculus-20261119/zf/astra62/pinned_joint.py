from pathlib import Path
from itertools import product
import hashlib,json
from pinned_neutral import base,num,check,active,root,meta
opts={tuple(k):list(map(tuple,v)) for k,v in json.loads((root/'pinned207-neutrals.json').read_text())['neutral_actions']}
report=[];valid=[]
def save(edit,tag):
    states=sorted(active(edit));names={q:i for i,q in enumerate(states)};names[num]=len(states)
    lit=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[t]}\n' for (q,b),(w,d,t) in sorted({**base,**edit}.items()) if q in names and q!=num)
    (root/(tag+'.tm')).write_bytes(lit.encode())
    (root/(tag+'.sites.json')).write_bytes((root/'pinned207.sites.json').read_bytes())
    mm=dict(meta,states=len(states),sha256=hashlib.sha256(lit.encode()).hexdigest(),decoder_entry=names[meta['decoder_entry']],native_to_dense={k:names[v] for k,v in meta['native_to_dense'].items() if v in names},edits=[[k,ac] for k,ac in edit.items()])
    (root/(tag+'-receipt.json')).write_text(json.dumps(mm,indent=2))
    return mm
for z in range(1,num):
    ks=[k for k,v in base.items() if v[2]==z]
    sets=[[ac for ac in opts.get(k,[]) if ac[2]!=z] for k in ks]
    if not ks or not all(sets):continue
    checked=0;passed=0
    for vv in product(*sets):
        checked+=1;ed=dict(zip(ks,vv))
        if check(ed):
            passed+=1;tag=f'joint-{z}-{passed}';mm=save(ed,tag);valid.append([tag,mm['states'],mm['sha256']])
    report.append(dict(target=z,incoming=ks,combinations=checked,passes=passed))
(root/'pinned207-joint.json').write_text(json.dumps({'trials':report,'survivors':valid},indent=2))
print(report,valid[:5])

