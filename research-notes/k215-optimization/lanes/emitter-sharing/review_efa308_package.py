from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'efa-independent-review'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
pkg=L/'efa-runtime/efa308-native-pa';a=json.loads((pkg/'artifact.json').read_text());src=pkg/'source.sites.json';native=pkg/'machine.native.tm';dense=pkg/'machine.tm'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src)==a['source_sha256']=='4ba97fe587cc2e52759f8763a62d4fa7b5b6433758e1c230d72c04a2bf11566b'
assert sha(native)==a['native_sha256']=='4d107e8abd5689f6a40de9b2b7f34abf0ba5c3ab245286296895b7ed6e1ebc46'
assert sha(dense)==a['dense_sha256']=='ce74c6501f66109162aff1e02f18b3fb6e7f83a4e3ba6ce2b1783738f29e550b'
assert (pkg/'artifact.json').read_bytes()==(L/'efa-runtime/efa308-summary.json').read_bytes()
def parse(p):
 out={}
 for line in p.read_text().splitlines():
  if line.startswith('#'):continue
  q,b,w,d,z=line.split();key=int(q),int(b);assert key not in out
  assert d in ['L','R'];out[key]=(int(w),1 if d=='R'else-1,int(z))
 return out
T=parse(native);D=parse(dense);labels=[74]+sorted({q for q,b in T}-{74});assert len(labels)==308 and 254 not in labels
assert set(T)=={(q,b)for q in labels for b in[0,1]};assert set(D)=={(q,b)for q in range(308)for b in[0,1]}
mapping=dict(enumerate(labels));mapping[308]=254
for (q,b),(w,d,z)in D.items():assert T[mapping[q],b]==(w,d,mapping[z])
reach={74};todo=[74]
for q in todo:
 for b in[0,1]:
  z=T[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
rows=json.loads(src.read_text());runtimepath=Path(a['runtime']['receipt']);assert sha(runtimepath)==a['runtime']['receipt_sha256'];r=json.loads(runtimepath.read_text())
assert r['status']=='RUNTIME_ONLY_PASS'and r['source_sha256']==sha(src)and r['table_sha256']==sha(native)
assert r['cases_checked']==r['expected_cases']==sum(2 if op=='CD'else 1 for _,op,_ in rows)==9058
assert not r['failures']and not r['native_box_mismatches']and r['frame_padding']==64
assert r['checker_sha256']==sha(L/'efa-runtime/check_efa_candidate_v2.py')
assert r['runtime_sha256']==sha(L/'formula-encoding/pa196-backend/runtime_footprint.py') if (L/'formula-encoding/pa196-backend/runtime_footprint.py').exists()else r['runtime_sha256']==sha(L/'emitter-sharing/runtime_footprint.py')
box=json.loads((L/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())
for x in box['rows']:assert T[x['q'],x['read']]==(x['write'],x['direction'],x['target'])
startupfile=Path(a['startup']['receipt']);assert sha(startupfile)==a['startup']['receipt_sha256'];boot=json.loads(startupfile.read_text());reference=L/'q-machine/pa-q-first-ax-bootstrap.json';ref=json.loads(reference.read_text())
assert boot['reference_sha256']==sha(reference)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
assert boot['source_sha256']==sha(src)and boot['native_sha256']==sha(native)
assert boot['status']=='EXACT_CANDIDATE_STARTUP_PASS'and boot['steps']==ref['steps']==128704
assert boot['native_root']==84 and boot['head']==ref['head']==-2 and boot['source_ordinal']==50
assert boot['used_rows']==ref['used_rows']
for key in boot['used_rows']:assert T[tuple(key)]==e.T[tuple(key)]
f=boot['complete_frame'];path=rows[50][0];assert boot['candidate_source_path']==f['path']==a['startup']['candidate_source_path']==path
assert f['op']==rows[50][1:]and f['site']==50 and f['gap_marker']==77 and f['left']==[-1]
assert f['physical_file']==ref['final_frame']['physical_file']and f['logical_registers']==ref['final_frame']['logical_registers']
right=[int(b)for b in path]+[0]*(77-len(path))+[1]
for value in f['physical_file']:right+=[0]+[1]*(value+1)
expected=sorted({-1}|{i for i,b in enumerate(right)if b})
assert expected==f['relative_ones']==ref['final_frame']['relative_ones']
bits=''.join(str(int(i in expected))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
contractpath=Path(a['source_contract']);assert sha(contractpath)==a['source_contract_sha256'];c=json.loads(contractpath.read_text());review=json.loads((O/'source-review.json').read_text())
assert c['source_sha256']==review['source_sha256']==sha(src)and c['stack_heads']==21 and c['symbolic_word_checks']==27
assert c['emission_order_original_zero_based_rows']==review['row_order_zero_based'][:-1]
assert c['inverse_original_row_to_top_counted_head']==review['inverse_selectors']
assert a['prior311_summary_sha256']==sha(L/'efa-runtime/efa311-summary.json')
result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_INDEPENDENT_EFA308_PACKAGE_REVIEW','artifact_sha256':sha(pkg/'artifact.json'),'source_sha256':sha(src),'native_sha256':sha(native),'dense_sha256':sha(dense),'reachable_states':len(reach),'rows':len(T),'dense_native_bijection':True,'runtime_cases_recomputed':9058,'runtime_receipt_and_checker_hashes_match':True,'native_box_rows_checked':len(box['rows']),'startup_preserved_rows':len(boot['used_rows']),'startup_candidate_frame_reconstructed':True,'source_ordinal':50,'candidate_path':path,'source_contract_and_inverse_selectors_match_independent_review':True,'old311_preserved':True,'full_runtime_or_startup_replayed':False,'scope':'Independent source, packaging, retained runtime/startup evidence and concrete frame audit. No new kernel theorem.'}
(O/'package-review.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
