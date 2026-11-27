from search_decoder import *
source=ROOT/'dp-gate-startup-fresh32'/'candidate.native.tm'
T=read(source);reachable={START};work=[START]
while work:
    q=work.pop()
    for b in (0,1):
        target=T[q,b][2]
        if target!=HALT and target not in reachable:reachable.add(target);work.append(target)
assert reachable=={q for q,b in T} and len(reachable)==205
labels=[START]+sorted(reachable-{START});mapping={q:i for i,q in enumerate(labels)};mapping[HALT]=205
dense=''.join(f'{mapping[q]} {b} {w} {"R" if d==1 else "L"} {mapping[z]}\n' for q in labels for b in (0,1) for w,d,z in [T[q,b]])
out=source.parent/'candidate205.tm';out.write_bytes(dense.encode())
receipt={'states':205,'reachable_states':len(reachable),'rows':len(T),'native_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'dense_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'start_native':START,'start_dense':0,'halt_native':HALT,'halt_dense':205,'native_to_dense':mapping}
(source.parent/'dense-binding.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:v for k,v in receipt.items() if k!='native_to_dense'}))
