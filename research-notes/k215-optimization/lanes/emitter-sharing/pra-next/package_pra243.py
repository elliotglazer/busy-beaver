from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,sys
H=Path(__file__).resolve().parent;L=H.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=H/'swap-S-L.sites.json';allocation=H/'swap-S-L-cb0-allocation';native=allocation/'candidate.native.tm'
assert sha(source)=='6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c'
assert sha(native)=='eafd9711fb2b8d4e281e10e3d738f56d303d970200c61e6618028baf759cb14d'
r=json.loads((allocation/'runtime64.json').read_text());sr=json.loads((H/'swap-S-L-result.json').read_text());tr=json.loads((H/'pra243-transport-result.json').read_text())
assert r['status']=='PASS' and r['cases_checked']==r['expected_cases']==5117 and not r['failures'] and not r['native_box_mismatches']
assert r['source_sha256']==sha(source)and r['table_sha256']==sha(native)
assert tr['m12_command_identities']==18 and sr['exact_word_and_CFG'] and sr['primitive_delta']==-16 and tr['source_sha256']==sha(source)
assert sr['source_sha256']==sha(source)
# Recheck the retained-schema proof without importing the generator.
sys.path.insert(0,str(L/'pra-machine'))
from check_pra12_calibration import Check
certfile=H/'delete-right-id-certificate.json';cert=json.loads(certfile.read_text());c=Check(cert);values=[];used=set()
assert cert['premises']==[]
for i,row in enumerate(cert['proof']):
 if row[0]=='AX':assert row[1]!=1;v=c.schema(*row[1:]);used.add(row[1])
 else:
  assert row[0]=='MP'and all(0<=j<i for j in row[1:]);major=c.nodes[values[row[1]]];assert major[0]=='Imp'and major[1]==values[row[2]];v=major[2]
 values.append(v)
a=c.put('parameter','a');I=c.P(c.put('L'),c.put('R'))
assert values[cert['conclusion']['line']]==cert['conclusion']['formula']==c.E(c.C(a,I),a)
T={}
for line in native.read_text().splitlines():
 if not line or line.startswith('#'):continue
 q,b,w,d,z=line.split();key=(int(q),int(b));assert key not in T;T[key]=(int(w),1 if d=='R'else-1,int(z))
labels=[74]+sorted({q for q,b in T}-{74});assert len(labels)==243 and 254 not in labels and len(T)==486
rows=json.loads(source.read_text());bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json';boot=json.loads(bootfile.read_text());assert sha(bootfile)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
path=rows[50][0];right=[int(x)for x in path]+[0]*(77-len(path))+[1]
for v in boot['final_frame']['physical_file']:right +=[0]+[1]*(v+1)
expected=set(boot['final_frame']['left'])|{i for i,b in enumerate(right)if b}
q,head,tape,read=74,0,set(),set()
for _ in range(boot['steps']):
 assert q!=254;key=q,int(head in tape);read.add(key);w,d,q=T[key]
 if w:tape.add(head)
 else:tape.discard(head)
 head+=d
relative=sorted(i-head for i in tape)
assert q==84 and head==-2 and relative==sorted(expected)
assert sorted(read)==[tuple(x)for x in boot['used_rows']]
bits=''.join(str(int(i in expected))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
mp={q:i for i,q in enumerate(labels)};mp[254]=243;inv={v:k for k,v in mp.items()}
dense=''.join(f'{mp[q]} {b} {w} {"R"if d==1 else"L"} {mp[z]}\n'for q in labels for b in(0,1)for w,d,z in[T[q,b]]).encode()
for line in dense.decode().splitlines():
 q,b,w,d,z=line.split();assert T[inv[int(q)],int(b)]==(int(w),1 if d=='R'else-1,inv[int(z)])
reach={74};todo=[74]
for q in todo:
 for bit in(0,1):
  z=T[q,bit][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
out=H/'pra243-S-L';out.mkdir(exist_ok=True)
def put(p,b):
 if p.exists():assert p.read_bytes()==b,p
 else:p.write_bytes(b)
put(out/'machine.native.tm',native.read_bytes());put(out/'machine.tm',dense);put(out/'source.sites.json',source.read_bytes())
frame=dict(boot['final_frame']);frame.update(path=path,op=rows[50][1:],relative_ones=relative)
startup={'status':'EXACT_CANDIDATE_STARTUP_PASS','source_sha256':sha(source),'native_sha256':sha(native),'steps':boot['steps'],'native_root':84,'head':head,'source_ordinal':50,'candidate_source_path':path,'gap_marker':77,'complete_frame':frame,'candidate_specific_tape_reconstruction':True,'reference_sha256':sha(bootfile),'used_rows':sorted(read)}
put(out/'startup.json',(json.dumps(startup,indent=2)+'\n').encode())
files=[source,native,out/'machine.tm',allocation/'runtime64.json',allocation/'runtime-resources.json',H/'swap-S-L-result.json',H/'pra243-transport-result.json',H/'pra243-calibration.txt',H/'delete-right-id-source-result.json',certfile,H/'delete-right-id-proof-result.json',H/'delete-right-id-calibration.txt',out/'startup.json',L/'pra-machine/conventional-pra-calibration.txt',L/'pra-machine/pra-equation-tag2-calibration.txt']
artifact={'utc':datetime.now(timezone.utc).isoformat(),'status':'RESEARCH_CANDIDATE_SOURCE_RUNTIME_STARTUP_PASS','states':243,'rows':486,'reachable_states':243,'source_metrics':sr['metrics'],'source_sha256':sha(source),'native_sha256':sha(native),'dense_sha256':sha(out/'machine.tm'),'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':243,'initial_tape':'all zero','runtime_cases':5117,'startup_steps':boot['steps'],'stack_heads':12,'retained_old_schemas':[0,2,3,4,5,6,7,8,9,10,11],'derived_deleted_schema':1,'proof_rows':len(values),'proof_axiom_indices':sorted(used),'remaining_source_rows':11,'machine_goal':1,'falsity_bridge':13948,'arithmetic_target':82,'term_atoms':{'Z':0,'S':5,'L':1,'R':9},'identity_verified':True,'kernel_theorem':False,'PA_internal':False,'files':[{'path':str(p),'sha256':sha(p),'bytes':p.stat().st_size}for p in files],'calibration':'A term/formula involution swaps term atoms S/L while preserving the native formula halt atom. This transports all AX/MP proofs to/from PRA244, including the inherited uniform194-line right-identity deletion proof. Conventional PRA comparison; no kernel or internal PA proof.'}
(out/'artifact.json').write_text(json.dumps(artifact,indent=2)+'\n');print(json.dumps({k:artifact[k]for k in('status','states','source_sha256','native_sha256','dense_sha256','runtime_cases','startup_steps')}))
