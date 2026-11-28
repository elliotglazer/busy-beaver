from pathlib import Path
import sys,hashlib,json,re
L=Path(sys.argv[1]);sys.dont_write_bytecode=True
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
s=Path('sefa21.sites.json');path=Path('allocation/candidate.native.tm');rows=json.loads(s.read_text());native=path.read_bytes()
assert sha(s)=='936c58b9009b225ed4a24ffa8216be1d6454981a625f3bc4d6fd5ccc660e5080' and sha(path)=='65e31c4ebc17df3355f30d87c06d54acb0b67e29c07fa177dd7895eceb8d9d15'
assert native.startswith(b'#! start 74\n');T=e.b.read_table(native.replace(b'#! start 74\n',b'#! start 0\n',1))
r=json.loads(Path('runtime64.json').read_text());assert r['status']=='RUNTIME_ONLY_PASS' and r['expected_cases']==r['cases_checked']==8804 and not r['failures'] and not r['native_box_mismatches']
bootpath=L/'q-machine/pa-q-first-ax-bootstrap.json';assert sha(bootpath)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
boot=json.loads(bootpath.read_text());expectpath=rows[50][0];right=[int(x) for x in expectpath]+[0]*(77-len(expectpath))+[1]
for v in boot['final_frame']['physical_file']:right+=[0]+[1]*(v+1)
expected=set(boot['final_frame']['left'])|{i for i,b in enumerate(right) if b}
q=74;head=0;tape=set();used=set()
for _ in range(boot['steps']):
 b=int(head in tape);used.add((q,b));w,d,q=T[q,b]
 if w:tape.add(head)
 else:tape.discard(head)
 head+=d
assert (q,head)==(84,-2) and {a-head for a in tape}==expected
assert used==set(map(tuple,boot['used_rows'])) and all(T[k]==e.T[k] for k in used)
assert [i for i,(code,*_) in enumerate(rows) if ''.join(map(str,right[:77])).startswith(code)]==[50]
labels=[74]+sorted(set(q for q,b in T)-{74})
assert len(labels)==360 and 254 not in labels and len(T)==720
mapping={q:i for i,q in enumerate(labels)};mapping[254]=360
data=''.join(f'{mapping[q]} {b} {v} {"R" if d==1 else "L"} {mapping[t]}\n' for q in labels for b in [0,1] for v,d,t in [T[q,b]]).encode()
Path('sefa360.tm').write_bytes(data)
receipt=dict(states=360,rows=720,initial=0,halt=360,startup_steps=boot['steps'],final_head=head,native_control=q,first_instruction=50,symbolic_cases=8804,blank_full_frame_match=True,source_sha256=sha(s),native_sha256=sha(path),dense_sha256=sha(Path('sefa360.tm')))
Path('physical.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))

