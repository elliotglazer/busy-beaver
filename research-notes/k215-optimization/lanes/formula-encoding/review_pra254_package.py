"""Independent small package validation for PRA254, without runtime replay."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
P=L/'emitter-sharing/horn-rho-replacement/pra254'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
artfile=P/'artifact.json';a=json.loads(artfile.read_text())
assert a['status']=='PRA254_RESEARCH_SOURCE_RUNTIME_STARTUP_CHECKED'
for filename,key in [('source.sites.json','source_sha256'),('machine.native.tm','native_sha256'),('machine.tm','dense_sha256')]:
 assert sha(P/filename)==a[key]
assert a['source_sha256']=='6b04896c3cac1d28294fdb8f3957549c6c6abdc527d830569cc498f55e0d960b'
assert a['native_sha256']=='1abfffa33f4e35a05cec23c4e749c445fe6e7e089cdb452a14e4fc1986e8fd39'
assert a['dense_sha256']=='4adddedbea81cdbb2317ed815abca36305192d062bd5e5673767fc8e6ad33f27'
source_review=Path(a['source_review']);assert sha(source_review)==a['source_review_sha256']
sr=json.loads(source_review.read_text());assert sr['status']=='PASS_REPAIRED_SOURCE_IDENTITY' and sr['repaired_source_sha256']==a['source_sha256']
assert sha(Path(sr['prior_independent_review']))==sr['prior_review_sha256']
def parse(p):
 out={};start=0
 for row in p.read_text().splitlines():
  if row.startswith('#! start '):start=int(row[9:]);continue
  q,b,w,d,z=row.split();q,b,w,z=map(int,(q,b,w,z))
  assert b in(0,1) and w in(0,1) and d in('L','R') and(q,b)not in out
  out[q,b]=(w,1 if d=='R'else-1,z)
 return start,out
start,T=parse(P/'machine.native.tm');ds,D=parse(P/'machine.tm')
labels=[74]+sorted({q for q,b in T}-{74})
assert start==a['native_start']==74 and ds==a['dense_start']==0
assert a['native_halt']==a['dense_halt']==254 and 254 not in labels
assert len(labels)==a['states']==a['reachable_states']==254
assert set(T)=={(q,b)for q in labels for b in(0,1)} and len(T)==a['rows']==508
assert set(D)=={(q,b)for q in range(254)for b in(0,1)}
mapping={q:i for i,q in enumerate(labels)};mapping[254]=254
for(q,b),(w,d,z)in T.items():assert D[mapping[q],b]==(w,d,mapping[z])
reach={74};pending=[74]
for q in pending:
 for b in(0,1):
  z=T[q,b][2]
  if z!=254 and z not in reach:reach.add(z);pending.append(z)
assert reach==set(labels)
rtfile=Path(a['runtime']);assert sha(rtfile)==a['runtime_sha256']
r=json.loads(rtfile.read_text())
assert r['status']=='RUNTIME_ONLY_PASS' and r['startup_status']=='OPEN'
assert r['source_sha256']==a['source_sha256'] and r['table_sha256']==a['native_sha256']
assert sha(Path(r['source']))==r['source_sha256'] and sha(Path(r['table']))==r['table_sha256']
rows=json.loads((P/'source.sites.json').read_text())
expected=sum(2 if op=='CD'else 1 for _,op,_ in rows)
assert expected==r['expected_cases']==r['cases_checked']==a['cases_checked']==5423
assert not r['failures'] and not r['native_box_mismatches']
assert r['frame_padding']==a['runtime_base_gap']==64 and r['states']==254 and r['native_start']==74
assert sha(L/'efa-runtime/check_efa_candidate_v2.py')==r['checker_sha256']
assert sha(H/'pa196-backend/runtime_footprint.py')==r['runtime_sha256']
read={tuple(x)for x in r['coverage']['read_rows']};unread={tuple(x)for x in r['coverage']['unread_rows']}
assert not read&unread and read|unread==set(T)
# Startup is separately retained in the completed artifact; runtime's OPEN is
# deliberately not misreported as a runtime-level startup check.
bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json'
assert sha(bootfile)==a['startup_reference_sha256']=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
boot=json.loads(bootfile.read_text())
assert boot['status']=='EXACT_ORIGINAL_PA_FIRST_AX_FRAME'
assert a['startup_steps']==boot['steps']==128704
assert {k:v for k,v in a['startup_complete_frame'].items() if k!='path'}=={k:v for k,v in boot['final_frame'].items() if k!='path'}
f=a['startup_complete_frame']
assert a['startup_entry_ordinal']==f['site']==50 and a['startup_gap']==f['gap_marker']==77
assert f['logical_registers']==[4,0,0,0,0,0,0,0,0] and f['file_error'] is None
assert rows[50][0]==f['path'] and rows[50][1:]==f['op']
ones=set(f['relative_ones']);bits=''.join(str(int(i in ones))for i in range(77))
assert [i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
# Compare exactly the startup-used and native-box action footprints, no replay.
sys.path.insert(0,str(H/'pa196-backend'))
import baseline as base
for key in boot['used_rows']:assert T[tuple(key)]==base.T[tuple(key)]
boxfile=H/'pa196-backend/native-box-protected-rows.json';box=json.loads(boxfile.read_text())
for row in box['rows']:assert T[row['q'],row['read']]==(row['write'],row['direction'],row['target'])
assert base.s.metrics(base.s.tree(rows))==a['source_metrics']==sr['metrics']
# The allocator's native_table_sha256 denotes its input reference table T.
allocfile=P.parent/'pra-allocation/allocation.json';alloc=json.loads(allocfile.read_text())
assert alloc['status']=='PREFIX_PASS' and alloc['source_sha256']==a['source_sha256'] and alloc['states']==254
assert alloc['native_table_sha256']==hashlib.sha256(base.b.table_bytes(base.T,start=74)).hexdigest()
assert sha(L/'pra-runtime/pra-native-pa.sites.json')=='58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'
report={'status':'PASS_INDEPENDENT_PRA254_PACKAGE_REVIEW','artifact':str(artfile),'artifact_sha256':sha(artfile),'source_sha256':a['source_sha256'],'native_sha256':a['native_sha256'],'dense_sha256':a['dense_sha256'],'states':254,'complete_rows':508,'reachable_working_states':254,'dense_native_bijective_identity':True,'source_review_chain_exact':True,'retained_runtime_cases':5423,'runtime_expected_cases_recomputed_from_source':True,'runtime_and_checker_hashes_exact':True,'retained_startup_steps':128704,'retained_startup_complete_frame_exact':True,'candidate_startup_frame_parse':{'source_ordinal':50,'source_path':rows[50][0],'unique_matching_leaf_from_all_77_stored_tape_bits':True,'stored_reference_path':boot['final_frame']['path'],'same_complete_tape_head_and_root_state_asserted_by':'package_pra254.py: exact128704-step candidate replay, q==84, h==boot head, relative ones equality, used-row equality'},'startup_packager_sha256':sha(L/'emitter-sharing/package_pra254.py'),'startup_used_rows_match_pinned_reference':len(boot['used_rows']),'native_box_rows_exact':len(box['rows']),'runtime_gap64_startup_gap77_compatible':True,'allocation_input_reference_hash_explained':True,'prior_PRA257_source_unchanged':True,'scope':'Small independent hashes, table identity, complete transition/reachability and retained source/runtime/startup evidence review. No runtime or startup replay. Python research validation, not a new kernel or internal-PA proof.'}
(H/'pra254-package-independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
