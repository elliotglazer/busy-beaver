"""Independent PRA253 package audit; retain existing runtime/startup replay."""
from pathlib import Path
import json,hashlib,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
P=L/'emitter-sharing/horn-rho-deletion/pra253'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def parse(p):
 rows={};start=0
 for line in p.read_text().splitlines():
  if line.startswith('#! start '):start=int(line[9:]);continue
  if not line.strip():continue
  q,r,w,d,z=line.split();q,r,w,z=map(int,(q,r,w,z))
  assert r in(0,1)and w in(0,1)and d in('L','R')and(q,r)not in rows
  rows[q,r]=(w,1 if d=='R'else-1,z)
 return start,rows

def main():
 artifact=P/'artifact.json';a=json.loads(artifact.read_text())
 assert a['status']=='PRA253_RESEARCH_SOURCE_RUNTIME_STARTUP_CHECKED'
 for name,key in(('source.sites.json','source_sha256'),('machine.native.tm','native_sha256'),('machine.tm','dense_sha256')):assert sha(P/name)==a[key]
 assert a['source_sha256']=='f933d1d1e535bcf002fc172094014529af89240f615c91277dec459b2ea45e94'
 assert a['native_sha256']=='a1e4953d8f9ef23a197a83ed64cacf4c11f9a61fe23296d0f997311c1f06a660'
 assert a['dense_sha256']=='2069a3a1953621ab50c8ba95f495f07f954e68103e0dfd9fc5659b78ee4f3b2e'
 review=Path(a['source_review']);assert review==H/'pra-single-dummy-review.json'
 assert sha(review)==a['source_review_sha256'];sr=json.loads(review.read_text())
 assert sr['status']=='PRA_SINGLE_DUMMY_SOURCE_COMMAND_REVIEW_PASS'
 assert sr['candidate_source_sha256']==a['source_sha256']and sr['m']==13 and sr['symbolic_command_identities']==19
 assert sha(Path(sr['candidate_source']))==a['source_sha256']
 start,T=parse(P/'machine.native.tm');dstart,D=parse(P/'machine.tm')
 labels=[74]+sorted({q for q,r in T}-{74})
 assert start==a['native_start']==74 and dstart==a['dense_start']==0
 assert a['native_halt']==254 and a['dense_halt']==253
 assert 254 not in labels and len(labels)==a['states']==a['reachable_states']==253
 assert set(T)=={(q,r)for q in labels for r in(0,1)}and len(T)==a['rows']==506
 assert set(D)=={(q,r)for q in range(253)for r in(0,1)}
 mapping={q:i for i,q in enumerate(labels)};mapping[254]=253
 for(q,r),(w,d,z)in T.items():assert D[mapping[q],r]==(w,d,mapping[z])
 seen={74};todo=[74]
 for q in todo:
  for bit in(0,1):
   z=T[q,bit][2]
   if z!=254 and z not in seen:seen.add(z);todo.append(z)
 assert seen==set(labels)
 rtfile=Path(a['runtime']);assert sha(rtfile)==a['runtime_sha256'];rt=json.loads(rtfile.read_text())
 assert rt['status']=='RUNTIME_ONLY_PASS'and rt['startup_status']=='OPEN'
 assert rt['source_sha256']==a['source_sha256']and rt['table_sha256']==a['native_sha256']
 assert sha(Path(rt['source']))==a['source_sha256']and sha(Path(rt['table']))==a['native_sha256']
 rows=json.loads((P/'source.sites.json').read_text())
 expected=sum(2 if op=='CD'else 1 for _,op,_ in rows)
 assert len(rows)==4181 and expected==rt['expected_cases']==rt['cases_checked']==a['cases_checked']==5396
 assert not rt['failures']and not rt['native_box_mismatches']
 assert rt['states']==253 and rt['frame_padding']==a['runtime_base_gap']==64 and rt['native_start']==74
 assert sha(L/'efa-runtime/check_efa_candidate_v2.py')==rt['checker_sha256']
 assert sha(L/'formula-encoding/pa196-backend/runtime_footprint.py')==rt['runtime_sha256']
 read={tuple(x)for x in rt['coverage']['read_rows']};unread={tuple(x)for x in rt['coverage']['unread_rows']}
 assert len(read)==len(rt['coverage']['read_rows'])and len(unread)==len(rt['coverage']['unread_rows'])
 assert not read&unread and read|unread==set(T)
 # Transfer the retained blank-startup execution using exact equality of
 # every transition it reads. Do not rerun its128704 steps.
 bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json';assert sha(bootfile)==a['startup_reference_sha256']=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
 boot=json.loads(bootfile.read_text());assert boot['status']=='EXACT_ORIGINAL_PA_FIRST_AX_FRAME'
 assert a['startup_steps']==boot['steps']==128704 and boot['native_start']==74 and boot['native_root']==84 and boot['head']==-2
 sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as base
 for key in boot['used_rows']:assert T[tuple(key)]==base.T[tuple(key)]
 f=a['startup_complete_frame'];oldf=boot['final_frame']
 assert {k:v for k,v in f.items()if k!='path'}=={k:v for k,v in oldf.items()if k!='path'}
 assert a['startup_reference_path']==oldf['path']and a['candidate_frame_reconstructed_and_checked']
 assert a['startup_entry_ordinal']==f['site']==50 and a['startup_gap']==f['gap_marker']==77
 assert f['left']==[-1]and f['logical_registers']==[4,0,0,0,0,0,0,0,0]and f['file_error']is None
 assert rows[50][0]==f['path']and rows[50][1:]==f['op']
 right=[int(x)for x in f['path']]+[0]*(77-len(f['path']))+[1]
 for n in f['physical_file']:assert n>=0;right +=[0]+[1]*(n+1)
 reconstructed=sorted({-1}|{i for i,bit in enumerate(right)if bit})
 assert reconstructed==f['relative_ones']==oldf['relative_ones']
 bits=''.join(str(int(i in reconstructed))for i in range(77))
 assert [i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
 boxfile=L/'formula-encoding/pa196-backend/native-box-protected-rows.json';box=json.loads(boxfile.read_text())
 for row in box['rows']:assert T[row['q'],row['read']]==(row['write'],row['direction'],row['target'])
 assert base.s.metrics(base.s.tree(rows))==a['source_metrics']
 allocfile=P.parent/'pra-allocation/allocation.json';alloc=json.loads(allocfile.read_text())
 assert alloc['status']=='PREFIX_PASS'and alloc['source_sha256']==a['source_sha256']and alloc['states']==253
 assert alloc['native_table_sha256']==hashlib.sha256(base.b.table_bytes(base.T,start=74)).hexdigest()
 # The accepted previous package is retained, not overwritten by this result.
 prior=L/'emitter-sharing/horn-rho-replacement/pra254';pa=json.loads((prior/'artifact.json').read_text())
 assert sha(prior/'source.sites.json')==pa['source_sha256']=='6b04896c3cac1d28294fdb8f3957549c6c6abdc527d830569cc498f55e0d960b'
 assert sha(prior/'machine.native.tm')==pa['native_sha256']and sha(prior/'machine.tm')==pa['dense_sha256']
 out={'status':'PASS_INDEPENDENT_PRA253_PACKAGE_REVIEW','artifact':str(artifact),'artifact_sha256':sha(artifact),'source_sha256':a['source_sha256'],'native_sha256':a['native_sha256'],'dense_sha256':a['dense_sha256'],'states':253,'complete_rows':506,'reachable_states':253,'dense_native_bijective_identity':True,'source_review_exact':True,'retained_runtime_cases':5396,'expected_cases_recomputed':True,'runtime_checker_hashes_exact':True,'runtime_read_rows':len(read),'runtime_unread_rows':len(unread),'startup_steps_transferred':128704,'startup_rows_equal_pinned_reference':len(boot['used_rows']),'candidate_specific_full_startup_frame_reconstructed':True,'candidate_startup_path':f['path'],'unique_source_entry':50,'startup_head':-2,'startup_state':84,'runtime_gap64_startup_gap77_compatible':True,'native_box_rows_exact':len(box['rows']),'prior_PRA254_retained':True,'no_runtime_or_startup_replay':True,'scope':'Independent small package/source/transition/receipt/startup-frame audit. Research validation only; no new kernel theorem or internal-PA proof.'}
 (H/'pra253-package-independent-review.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
