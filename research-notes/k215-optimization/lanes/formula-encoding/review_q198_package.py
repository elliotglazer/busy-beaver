"""Small independent Q198 package binding; no native/runtime replay."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;L=HERE.parent;Q=L/'q-machine';P=Q/'q198-prefix_seed_n'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
summaryfile=Q/'q198-prefix_seed_n-summary.json';artifact=P/'artifact.json';a=json.loads(artifact.read_text());assert artifact.read_bytes()==summaryfile.read_bytes()
assert a['states']==198 and a['source_sha256']=='d314395efe4bad1a6bba13e8de4976f3839522f7c50706c7fafb58d73df7bdc2'
for p,h in [('source','source_sha256'),('native_table','native_sha256'),('dense_table','dense_sha256'),('source_commands_receipt','source_commands_receipt_sha256'),('calibration','calibration_sha256')]:assert sha(Path(a[p]))==a[h]
assert a['native_sha256']=='701720711de517c234fbe07c756a9c4aeb402c6736b43d7f6e2b1b3c9d337e89'
assert a['dense_sha256']=='a677ef92ad229bb2d77d191483a0c307f487c35965fa65bc32de5093a182d961'
source_review=HERE/'prefix-seed-independent-source-review.json';sr=json.loads(source_review.read_text())
assert sr['status']=='PASS_INDEPENDENT_PREFIX_SEED_SOURCE_REVIEW'and sr['source_sha256']==a['source_sha256']and sr['source_metrics']==a['source_metrics']
math_review=L/'physical-folds/q-prefix-seed-math-audit.txt';assert sha(math_review)=='4de49322dafcb9da83ee86f3cff35f0382dca6dac3d203481068ab00cc6d1c83'
contract=json.loads((P/'source-contract.json').read_text());assert contract==a['source_contract']
assert contract['uniform_rows']==6 and contract['heads_before_saved_top']==7 and contract['initial_slot_seed']==3 and contract['N1_zero_instance']==148
assert contract['seed_selector']==sr['seed_selector']and contract['complete_N1_selector']==sr['N1_selector']
def parse(path):
 table={};start=0
 for line in path.read_text().splitlines():
  if line.startswith('#! start '):start=int(line[9:]);continue
  q,b,w,d,z=line.split();q,b,w,z=map(int,(q,b,w,z));assert b in(0,1)and w in(0,1)and d in('L','R')and(q,b)not in table
  table[q,b]=(w,1 if d=='R'else-1,z)
 return start,table
ns,T=parse(Path(a['native_table']));ds,D=parse(Path(a['dense_table']));labels=[74]+sorted({q for q,b in T}-{74})
assert ns==74 and ds==0 and len(labels)==198 and 254 not in labels
assert set(T)=={(q,b)for q in labels for b in(0,1)}and set(D)=={(q,b)for q in range(198)for b in(0,1)}
rename={q:i for i,q in enumerate(labels)};rename[254]=198
for(q,b),(w,d,z)in T.items():assert D[rename[q],b]==(w,d,rename[z])
reach={74};queue=[74]
for q in queue:
 for bit in(0,1):
  z=T[q,bit][2]
  if z!=254 and z not in reach:reach.add(z);queue.append(z)
assert len(reach)==198
rtfile=Path(a['runtime']['receipt']);assert sha(rtfile)==a['runtime']['receipt_sha256'];rt=json.loads(rtfile.read_text());rows=json.loads(Path(a['source']).read_text())
assert rt['status']=='PASS'and not rt['failures']and not rt['native_box_mismatches']
assert rt['source_sha256']==a['source_sha256']and rt['table_sha256']==a['native_sha256']and sha(Path(rt['table']))==a['native_sha256']
assert rt['cases_checked']==rt['expected_cases']==a['runtime']['cases']==sum(2 if op=='CD'else 1 for _,op,_ in rows)==3456
assert rt['frame_gap_constant']==64 and rt['checker_sha256']==sha(L/'pra-machine/check_pra_runtime64.py')and rt['runtime_sha256']==sha(HERE/'pa196-backend/runtime_footprint.py')
bootfile=Q/'pa-q-first-ax-bootstrap.json';assert sha(bootfile)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a';boot=json.loads(bootfile.read_text());frame=boot['final_frame']
assert a['startup']['steps']==128704 and a['startup']['entry_ordinal']==50 and a['startup']['gap']==77 and a['startup']['complete_tape_head_state_and_used_rows_checked']
assert a['startup']['logical_registers']==frame['logical_registers']and a['startup']['physical_file']==frame['physical_file']
path=rows[50][0];right=[int(x)for x in path]+[0]*(77-len(path))+[1]
for v in frame['physical_file']:right+=[0]+[1]*(v+1)
ones=set(frame['left'])|{i for i,b in enumerate(right)if b};assert sorted(ones)==frame['relative_ones']
bits=''.join(str(int(i in ones))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
sys.path.insert(0,str(HERE/'pa196-backend'));import baseline as base
for k in boot['used_rows']:assert T[tuple(k)]==base.T[tuple(k)]
assert a['source_metrics']==base.s.metrics(base.s.tree(rows))
prior=Q/'q200-goal_false_n-summary.json';assert sha(prior)=='018f66960ca6b7d13bca7110c703b76427d96f4e8d90a2cf163d51a5d5dc934d'
result={'status':'PASS_INDEPENDENT_Q198_SOURCE_AND_PACKAGE_REVIEW','artifact':str(artifact),'artifact_sha256':sha(artifact),'source_sha256':a['source_sha256'],'native_sha256':a['native_sha256'],'dense_sha256':a['dense_sha256'],'source_review':str(source_review),'source_review_sha256':sha(source_review),'mathematical_review':str(math_review),'mathematical_review_sha256':sha(math_review),'states':198,'reachable_states':198,'complete_rows':396,'dense_native_bijection':True,'retained_runtime_cases':3456,'runtime_receipt_sha256':sha(rtfile),'retained_startup_steps':128704,'candidate_startup_path':path,'full_frame_reconstructed_from_actual_candidate_path_and_physical_file':True,'unique_decoded_source_entry':50,'initial_constant3_begins_at_that_entry':True,'startup_used_rows_equal_reference':len(boot['used_rows']),'startup_packager_sha256':sha(Q/'package_adjunction.py'),'startup_evidence':'The retained package was produced by replaying the actual candidate table from blank, checking root84/head-2, complete relative ones and used rows, then decoding all77 path cells. This review independently reconstructed that full frame from the actual source path and matched the retained reference frame, without replaying execution.','prior_Q200_preserved':True,'scope':'Independent exact source/commands, table identity and retained runtime/startup package review. No duplicate runtime or startup replay; no new kernel/internal-PA proof.'}
(HERE/'q198-independent-review.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
