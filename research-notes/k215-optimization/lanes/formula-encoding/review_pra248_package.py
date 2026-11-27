"""Independent PRA248 package checks, without running machine simulation."""
from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent; L=HERE.parent
P=L/'emitter-sharing/pra-tag2/pra248'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
afile=P/'artifact.json';a=json.loads(afile.read_text())
assert a['status']=='PRA248_RESEARCH_SOURCE_RUNTIME_STARTUP_CHECKED'
pins={'source.sites.json':'8e5ba4b8cdc859fe62a173dfe7f0e36e2926ed17986e7e6b3bb3619a683e5118','machine.native.tm':'f1621baa038593e10687ea4efd44aff76a266093bd6c775172ad7caf1f0f2314','machine.tm':'88ab21216c5ca3aaca86ee650ecee66bbbebbbf07d627b77e4c7487af2462537'}
for name,key in [('source.sites.json','source_sha256'),('machine.native.tm','native_sha256'),('machine.tm','dense_sha256')]:assert sha(P/name)==a[key]==pins[name]
def parse(p):
 t={};start=0
 for line in p.read_text().splitlines():
  if line.startswith('#! start '):start=int(line[9:]);continue
  q,b,w,d,z=line.split();q,b,w,z=map(int,(q,b,w,z))
  assert b in(0,1) and w in(0,1) and d in('L','R') and (q,b)not in t
  t[q,b]=(w,1 if d=='R'else-1,z)
 return start,t
start,T=parse(P/'machine.native.tm');dense_start,D=parse(P/'machine.tm')
labels=[74]+sorted({q for q,b in T}-{74});m={q:i for i,q in enumerate(labels)};m[254]=248
assert start==a['native_start']==74 and dense_start==a['dense_start']==0
assert len(labels)==a['states']==a['reachable_states']==248 and 254 not in labels
assert set(T)=={(q,b)for q in labels for b in(0,1)} and len(T)==a['rows']==496
assert set(D)=={(q,b)for q in range(248)for b in(0,1)}
assert a['native_halt']==254 and a['dense_halt']==248
for(q,b),(w,d,z)in T.items():assert D[m[q],b]==(w,d,m[z])
reach={74};todo=[74]
for q in todo:
 for b in(0,1):
  z=T[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
rows=json.loads((P/'source.sites.json').read_text())
sys.path.insert(0,str(HERE/'pa196-backend'));import baseline as base
assert base.s.metrics(base.s.tree(rows))==a['source_metrics']
srfile=Path(a['source_review']);assert sha(srfile)==a['source_review_sha256'];sr=json.loads(srfile.read_text())
assert sr['status']=='PRA_EQUATION_TAG2_SOURCE_AND_COMMAND_CHECKS_PASS'
assert sr['source_sha256']==a['source_sha256']==sha(Path(sr['source']))
assert sr['new_metrics']==a['source_metrics'] and sr['formula_E_occurrences']==21
assert sr['target']==a['target']==10 and sr['bridge']==a['bridge']==268
assert sr['m13_symbolic_composition_pass'] and sr['symbolic_command_identities']==19 and sr['prefix0_to99_exact']
parent=L/'emitter-sharing/horn-rho-deletion/pra253/source.sites.json';assert sha(parent)==sr['parent_source_sha256']
# Independently compare the current full primitive word to the original term
# token stream, changing formula E only. This does not run the source builder.
sys.path.insert(0,str(L/'pra-runtime'));import pra_pa_driver as driver
orows=json.loads(parent.read_text());old=base.s.tree(orows);new=base.s.tree(rows)
tokens=[token for _,form in driver.axioms for token in driver.tokens(form)]
mac=dict(driver.mac);mac['E']=mac['R']
oldword=base.flat(old);newword=base.flat(new)
expected=oldword[:99]+sum((base.flat(mac[t])for t in tokens),())+oldword[4027:]
assert newword==expected and len(newword)==4160
og=base.s.graph_intervals(orows);ng=base.s.graph_intervals(rows);assert ng==base.s.graph_arithmetic(rows)[0]
def pos(i):
 if 99<=i<4027:assert i==99;return 99
 return i if i<99 else i-21
outside=list(range(99))+list(range(4027,len(orows)))
for i in outside:
 j=pos(i);assert rows[j][1:]==orows[i][1:] and ng[j]==[og[i][0],[pos(x)for x in og[i][1]]]
assert len(outside)==253
# Calibration is the separately reviewed finite-proof argument, reused here.
for entry in a['calibration']:assert sha(Path(entry['path']))==entry['sha256']
mathfile=L/'equality-seed/pra-tag2-independent-audit.json';math=json.loads(mathfile.read_text())
assert math['status']=='INDEPENDENT_PRA_TAG2_FORMULA_RECODING_PASS'
for name,digest in math['sources'].items():assert sha(L/'pra-machine'/name)==digest
rtfile=Path(a['runtime']);assert sha(rtfile)==a['runtime_sha256'];rt=json.loads(rtfile.read_text())
assert rt['status']=='RUNTIME_ONLY_PASS' and rt['startup_status']=='OPEN'
assert rt['source_sha256']==a['source_sha256']==sha(Path(rt['source']))
assert rt['table_sha256']==a['native_sha256']==sha(Path(rt['table']))
assert sum(2 if op=='CD'else 1 for _,op,_ in rows)==rt['expected_cases']==rt['cases_checked']==a['cases_checked']==5375
assert not rt['failures'] and not rt['native_box_mismatches'] and rt['states']==248
assert rt['frame_padding']==a['runtime_base_gap']==64
assert sha(L/'efa-runtime/check_efa_candidate_v2.py')==rt['checker_sha256']
assert sha(HERE/'pa196-backend/runtime_footprint.py')==rt['runtime_sha256']
read={tuple(x)for x in rt['coverage']['read_rows']};unread={tuple(x)for x in rt['coverage']['unread_rows']}
assert not read&unread and read|unread==set(T)
bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json';assert sha(bootfile)==a['startup_reference_sha256']
boot=json.loads(bootfile.read_text());f=a['startup_complete_frame']
assert boot['status']=='EXACT_ORIGINAL_PA_FIRST_AX_FRAME' and boot['steps']==a['startup_steps']==128704
assert boot['head']==-2 and a['startup_entry_ordinal']==f['site']==50 and a['startup_gap']==f['gap_marker']==77
assert rows[50][0]==f['path']=='101010010000' and rows[50][1:]==f['op']
assert f['left']==[-1] and f['logical_registers']==[4,0,0,0,0,0,0,0,0] and f['file_error']is None
right=[int(b)for b in f['path']]+[0]*(77-len(f['path']))+[1]
for value in f['physical_file']:right += [0]+[1]*(value+1)
ones=sorted({-1}|{i for i,b in enumerate(right)if b})
assert ones==f['relative_ones']==boot['final_frame']['relative_ones']
bits=''.join(str(int(i in ones))for i in range(77))
assert [i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
for key in boot['used_rows']:assert T[tuple(key)]==base.T[tuple(key)]
box=json.loads((HERE/'pa196-backend/native-box-protected-rows.json').read_text())
for row in box['rows']:assert T[row['q'],row['read']]==(row['write'],row['direction'],row['target'])
packager=L/'emitter-sharing/package_pra248.py'
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_INDEPENDENT_PRA248_PACKAGE_REVIEW','artifact':str(afile),'artifact_sha256':sha(afile),'source_sha256':a['source_sha256'],'native_sha256':a['native_sha256'],'dense_sha256':a['dense_sha256'],'states':248,'rows':496,'reachable_states':248,'dense_native_bijective_identity':True,'source_metrics':a['source_metrics'],'exact_primitive_word_and_253_outside_CFG_rows':True,'source_review_sha256':sha(srfile),'mathematical_review_reused':str(mathfile),'mathematical_review_sha256':sha(mathfile),'retained_runtime_cases':5375,'expected_cases_recomputed_from_source':True,'runtime_receipt_sha256':sha(rtfile),'runtime_checker_hashes_match':True,'retained_startup_steps':128704,'startup_source_ordinal':50,'startup_source_path':f['path'],'complete_candidate_frame_reconstructed':True,'unique_decode_of_all77_pointer_bits':True,'startup_used_rows_match_reference':len(boot['used_rows']),'native_box_rows_exact':len(box['rows']),'startup_packager':str(packager),'startup_packager_sha256':sha(packager),'startup_check_reviewed':'package_pra248.py lines17-35 replay this pinned native table from blank for128704 steps, assert root84/head-2, exact complete relative tape and used rows, then reconstruct the actual candidate ordinal50 frame. This review recomputed frame/unique source decoding without rerunning simulation.','scope':'Independent small source/receipt/table package review. Reuses separate finite-proof mathematics and existing symbolic runtime/blank startup receipts. No duplicate runtime or startup execution; no new kernel or internal-PA proof.'}
(HERE/'pra248-package-independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
