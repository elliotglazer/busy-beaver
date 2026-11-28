from pathlib import Path
import json,hashlib,sys
d=Path(__file__).resolve().parent
base=Path(sys.argv[1]);L=Path(sys.argv[2]);sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def table(file):
    out={}
    for line in file.read_text().splitlines():
        if line.startswith('#'):continue
        q,b,w,z,t=line.split();out[int(q),int(b)]=(int(w),1 if z=='R' else -1,int(t))
    return out
native=base/'allocation/candidate.native.tm';dense=base/'sefa360.tm';T=table(native);D=table(dense)
assert sha(native)=='65e31c4ebc17df3355f30d87c06d54acb0b67e29c07fa177dd7895eceb8d9d15' and sha(dense)=='c89414c3e40793235f2e4f70779193037335ee1aa7bb1125ee042a397b910b0e'
order=[74]+sorted(set(q for q,b in T)-{74});idx={q:i for i,q in enumerate(order)};idx[254]=360
assert all(D[idx[q],b]==(w,z,idx[t]) for (q,b),(w,z,t) in T.items())
run=json.loads((base/'runtime64.json').read_text());assert run['expected_cases']==run['cases_checked']==8804 and not run['failures'] and not run['native_box_mismatches'] and run['table_sha256']==sha(native)
used=set(map(tuple,run['coverage']['read_rows']))
boot=json.loads((L/'q-machine/pa-q-first-ax-bootstrap.json').read_text())
tape=set();q=74;h=0;start=set()
for _ in range(boot['steps']):
    b=int(h in tape);start.add((q,b));w,z,q=T[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=z
assert len(start)>0 and (q,h)==(84,-2) and start==set(map(tuple,boot['used_rows']))
used|=start
for bank in [L/'formula-encoding/pa196-backend/native-box-protected-rows.json',L/'q-machine/pa-q-startup-protected-rows.json']:
    for a in json.loads(bank.read_text())['rows']:
        k=a['q'],a['read'];assert T[k]==(a['write'],a['direction'],a['target']);used.add(k)
mask=bytes(int((order[q],b) in used) for q in range(360) for b in (0,1))
(d/'mask.bin').write_bytes(mask)
(d/'original.tm').write_bytes(dense.read_bytes())
print('marked',sum(mask),'states',sum(bool(mask[2*i] or mask[2*i+1]) for i in range(360)))

