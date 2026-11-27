"""Package EFA311 after exact blank startup replay and independent source review."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
import efa_pa_driver as a
H=Path(__file__).resolve().parent;L=H.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write_once(p,data):
 if p.exists():assert p.read_bytes()==data,p
 else:p.write_bytes(data)
def main():
 src=H/'efa-native-pa-safe.sites.json';native=H/'native-pa-allocation/candidate.native.tm';runtimepath=native.parent/'runtime64.json';reviewpath=L/'efa-machine/native-pa-safe-review.json';calibrationpath=L/'efa-machine/native-pa-conservativity-review.txt'
 assert sha(src)=='01ee9cce7fc4c6136de62b127ac9b84661b087e948b52b31fdb20566117c7ccb'
 assert sha(native)=='79153292bf46029b002416b37d1b2ee7d8ca0169e6918dbe35f2c8360eba4749'
 assert calibrationpath.is_file()
 prior=H/'efa20-bootstrap380/artifact.json';priorhash=sha(prior);old=json.loads(prior.read_text())
 assert old['states']==380 and sha(prior.parent/'machine.tm')==old['dense_sha256'] and sha(prior.parent/'machine.native.tm')==old['native_sha256']
 rt=json.loads(runtimepath.read_text());assert rt['status']=='PASS'and rt['cases_checked']==rt['expected_cases']==9506 and not rt['native_box_mismatches']
 assert rt['source_sha256']==sha(src)and rt['table_sha256']==sha(native)and rt['frame_gap_constant']==64
 review=json.loads(reviewpath.read_text());assert review['source_sha256']==sha(src)and review['status']=='PASS_ACTUAL_SOURCE_RECODING_REVIEW'
 assert review['exact_AST_match']and review['exact_whole_primitive_word']and review['exact_whole_CFG']and review['schemas']==20 and review['abstract_word_cases']==27
 raw=native.read_bytes();assert raw.startswith(b'#! start 74\n');T=a.e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
 labels=[74]+sorted({q for q,b in T}-{74});assert len(labels)==311 and 254 not in labels
 assert set(T)=={(q,b)for q in labels for b in(0,1)}and all(z in labels or z==254 for w,d,z in T.values())
 bootpath=L/'q-machine/pa-q-first-ax-bootstrap.json';boot=json.loads(bootpath.read_text())
 for key in boot['used_rows']:assert T[tuple(key)]==a.e.T[tuple(key)]
 q,h,tape,used=74,0,set(),set()
 for step in range(boot['steps']):
  assert q!=254;key=q,int(h in tape);used.add(key);w,d,q=T[key]
  if w:tape.add(h)
  else:tape.discard(h)
  h+=d
 relative=sorted(i-h for i in tape)
 assert q==84 and h==boot['head']and relative==boot['final_frame']['relative_ones']and sorted(used)==[tuple(x)for x in boot['used_rows']]
 rows=json.loads(src.read_text());bits=''.join(str(int(i in relative))for i in range(77));assert[i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
 mapping={q:i for i,q in enumerate(labels)};mapping[254]=311
 dense=''.join(f'{mapping[q]} {b} {w} {"R"if d==1 else"L"} {mapping[z]}\n'for q in labels for b in(0,1)for w,d,z in[T[q,b]]).encode()
 inverse={v:k for k,v in mapping.items()}
 for line in dense.decode().splitlines():
  q,b,w,d,z=line.split();assert T[inverse[int(q)],int(b)]==(int(w),1 if d=='R'else-1,inverse[int(z)])
 out=H/'efa311-native-pa';out.mkdir(exist_ok=True);write_once(out/'machine.native.tm',raw);write_once(out/'machine.tm',dense)
 reproducibility={p:sha(H/p)for p in('efa_pa_driver.py','repair_native_pa_zero.py','package_efa311.py')}
 result={'status':'RESEARCH_EFA20_SOURCE_RUNTIME_STARTUP_CHECKED','states':311,'symbols':2,'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':311,'initial_tape':'all zero','source':str(src),'source_sha256':sha(src),'source_metrics':a.s.metrics(a.s.tree(rows)),'native_table':str(out/'machine.native.tm'),'native_sha256':sha(out/'machine.native.tm'),'dense_table':str(out/'machine.tm'),'dense_sha256':sha(out/'machine.tm'),'dense_native_identity':True,'added_initializer_states':0,'prior_candidate_states':380,'state_saving':69,'source_review':str(reviewpath),'source_review_sha256':sha(reviewpath),'runtime':{'cases':9506,'base_gap':64,'arbitrary_additional_gap':True,'arbitrary_valid_spare_tail':True,'native_boxes_unchanged':True,'receipt':str(runtimepath),'receipt_sha256':sha(runtimepath)},'startup':{'steps':boot['steps'],'entry_ordinal':50,'gap':77,'complete_tape_head_state_and_rows_checked':True,'logical_registers':boot['final_frame']['logical_registers'],'physical_file':boot['final_frame']['physical_file'],'reference':str(bootpath),'reference_sha256':sha(bootpath)},'calibration':str(calibrationpath),'calibration_sha256':sha(calibrationpath),'reference_pins':a.pins,'original_frozen20_AST_sha256':a.sha(L/'efa-machine/efa-sum-formulas.json'),'prior380_artifact_sha256':priorhash,'reproducibility':reproducibility,'allocation_parameters':{'fresh':160,'limit_seconds':20,'engine':str(L/'q-machine/pa-q-startup-protected-rows.json')},'scope':'Exact formula recoding and conservative rho8/dummy extension of frozen20 Horn schemas, complete Python symbolic runtime and literal startup. Full EFA comparison remains a separately reviewed conventional argument; no new kernel or internal PA theorem.'}
 data=(json.dumps(result,indent=2)+'\n').encode();write_once(out/'artifact.json',data);write_once(H/'efa311-summary.json',data)
 assert sha(prior)==priorhash
 print(json.dumps({k:result[k]for k in('status','states','state_saving','source_sha256','native_sha256','dense_sha256','startup')}))
if __name__=='__main__':main()
