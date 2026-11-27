from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def put(p,data):
 if p.exists():assert p.read_bytes()==data,p
 else:p.write_bytes(data)
source=H/'efa19-identity25.sites.json';native=H/'identity25-allocation/candidate.native.tm';runtimefile=native.parent/'runtime64.json';contractfile=H/'identity25-command-contract.json'
assert sha(source)=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
assert sha(native)=='c23b4a6c93331a1e5f7c85ef9db577f810dd279a3fb3a736caae71759bc8342c'
r=json.loads(runtimefile.read_text());c=json.loads(contractfile.read_text());rows=json.loads(source.read_text())
assert r['status']=='RUNTIME_ONLY_PASS'and r['cases_checked']==r['expected_cases']==8278 and not r['failures']and not r['native_box_mismatches']
assert r['source_sha256']==sha(source)and r['table_sha256']==sha(native)and r['frame_padding']==64
assert c['source_sha256']==sha(source)and c['symbolic_word_checks']==26 and c['stack_heads']==20
raw=native.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));labels=[74]+sorted({q for q,b in T}-{74});assert len(labels)==303 and 254 not in labels
assert set(T)=={(q,b)for q in labels for b in(0,1)}
bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json';assert sha(bootfile)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a';boot=json.loads(bootfile.read_text())
for key in boot['used_rows']:assert T[tuple(key)]==e.T[tuple(key)]
path=rows[50][0];right=[int(x)for x in path]+[0]*(77-len(path))+[1]
for v in boot['final_frame']['physical_file']:right +=[0]+[1]*(v+1)
expected=set(boot['final_frame']['left'])|{i for i,b in enumerate(right)if b}
q,head,tape,used=74,0,set(),set()
for step in range(boot['steps']):
 assert q!=254;key=q,int(head in tape);used.add(key);w,d,q=T[key]
 if w:tape.add(head)
 else:tape.discard(head)
 head+=d
relative=sorted(i-head for i in tape)
assert q==84 and head==-2 and relative==sorted(expected)
assert sorted(used)==[tuple(x)for x in boot['used_rows']]
bits=''.join(str(int(i in expected))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
mapping={q:i for i,q in enumerate(labels)};mapping[254]=303;inv={v:k for k,v in mapping.items()}
dense=''.join(f'{mapping[q]} {b} {w} {"R"if d==1 else"L"} {mapping[z]}\n'for q in labels for b in(0,1)for w,d,z in[T[q,b]]).encode()
for line in dense.decode().splitlines():
 q,b,w,d,z=line.split();assert T[inv[int(q)],int(b)]==(int(w),1 if d=='R'else-1,inv[int(z)])
reach={74};todo=[74]
for q in todo:
 for b in(0,1):
  z=T[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
out=H/'efa303-identity25';out.mkdir(exist_ok=True)
put(out/'machine.native.tm',raw);put(out/'machine.tm',dense);put(out/'source.sites.json',source.read_bytes())
frame=dict(boot['final_frame']);frame.update(path=path,op=rows[50][1:],relative_ones=relative)
startup={'status':'EXACT_CANDIDATE_STARTUP_PASS','source_sha256':sha(source),'native_sha256':sha(native),'steps':boot['steps'],'native_root':84,'head':head,'source_ordinal':50,'candidate_source_path':path,'gap_marker':77,'complete_frame':frame,'candidate_specific_tape_reconstruction':True,'reference_sha256':sha(bootfile),'used_rows':sorted(used)}
put(out/'startup.json',(json.dumps(startup,indent=2)+'\n').encode())
files=[source,native,out/'machine.tm',runtimefile,contractfile,H/'eta-proof.json',H/'no-eta-calibration.txt',H/'no-eta-price.json',H/'identity25-adapters.json',H/'identity25-calibration.txt',H/'identity25-price.json',out/'startup.json',L/'efa-machine/efa-conventional-calibration.txt',L/'efa-machine/efa-sum-formulas.json']
a={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'RESEARCH_CANDIDATE_SOURCE_RUNTIME_STARTUP_PASS','states':303,'rows':606,'reachable_states':303,'source_metrics':e.s.metrics(e.s.tree(rows)),'source_sha256':sha(source),'native_sha256':sha(native),'dense_sha256':sha(out/'machine.tm'),'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':303,'initial_tape':'all zero','runtime_cases':8278,'startup_steps':128704,'stack_heads':20,'retained_old_schemas':c['remaining_old_schema_order'],'primitive_identity_code':25,'derived_deleted_schema':5,'remaining_source_rows':19,'machine_goal':1,'falsity_bridge':7324,'identity_verified':True,'kernel_theorem':False,'PA_internal':False,'files':[{'path':str(p),'sha256':sha(p),'bytes':p.stat().st_size}for p in files],'calibration':'Pair eta remains derivable. Primitive identity25 replaces literal P(L,R), with checked J=I and old-row Horn adapters, plus reverse code substitution h25=459. The two calculi have equivalent refutations. Existing conventional EFA comparison transfers; no status upgrade to kernel or internal arithmetic proof.'}
put(out/'artifact.json',(json.dumps(a,indent=2)+'\n').encode());print(json.dumps({k:a[k]for k in ['status','states','source_sha256','native_sha256','dense_sha256','runtime_cases','startup_steps']}))
