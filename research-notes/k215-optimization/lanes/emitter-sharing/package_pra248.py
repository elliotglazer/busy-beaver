from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'pra-tag2'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=L/'pra-machine/pra-equation-tag2.sites.json';native=O/'allocation/candidate.native.tm';rtfile=O/'allocation/runtime64.json';review=L/'pra-machine/pra-equation-tag2-source.json'
assert sha(src)=='8e5ba4b8cdc859fe62a173dfe7f0e36e2926ed17986e7e6b3bb3619a683e5118'
assert sha(native)=='f1621baa038593e10687ea4efd44aff76a266093bd6c775172ad7caf1f0f2314'
rt=json.loads(rtfile.read_text());assert rt['status']=='RUNTIME_ONLY_PASS'and rt['cases_checked']==rt['expected_cases']==5375 and not rt['failures']and not rt['native_box_mismatches']
assert rt['source_sha256']==sha(src)and rt['table_sha256']==sha(native)
raw=native.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));labels=[74]+sorted({q for q,b in T}-{74})
assert len(labels)==248 and 254 not in labels and set(T)=={(q,b)for q in labels for b in(0,1)}
bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json';boot=json.loads(bootfile.read_text())
for k in boot['used_rows']:assert T[tuple(k)]==e.T[tuple(k)]
q,h,tape,used=74,0,set(),set()
for step in range(boot['steps']):
 assert q!=254;key=q,int(h in tape);used.add(key);w,d,q=T[key]
 if w:tape.add(h)
 else:tape.discard(h)
 h+=d
relative=sorted(i-h for i in tape)
assert q==84 and h==boot['head']and relative==boot['final_frame']['relative_ones']and sorted(used)==[tuple(x)for x in boot['used_rows']]
rows=json.loads(src.read_text());bits=''.join(str(int(i in relative))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
candidate_frame=json.loads(json.dumps(boot['final_frame']))
candidate_frame['path']=rows[50][0]
candidate_frame['op']=rows[50][1:]
right=[int(b)for b in candidate_frame['path']]+[0]*(77-len(candidate_frame['path']))+[1]
for value in candidate_frame['physical_file']:right += [0]+[1]*(value+1)
expected_relative=sorted({-1}|{i for i,b in enumerate(right)if b})
assert relative==expected_relative, 'Actual startup tape differs from complete candidate source frame'
assert candidate_frame['relative_ones']==expected_relative
assert candidate_frame['site']==50 and candidate_frame['gap_marker']==77 and candidate_frame['left']==[-1]
assert q==84 and h==-2

mapping={q:i for i,q in enumerate(labels)};mapping[254]=248
inverse={v:k for k,v in mapping.items()};dense=''.join(f'{mapping[q]} {b} {w} {"R"if d==1 else"L"} {mapping[z]}\n'for q in labels for b in(0,1)for w,d,z in[T[q,b]]).encode()
for line in dense.decode().splitlines():
 q,b,w,d,z=line.split();assert T[inverse[int(q)],int(b)]==(int(w),1 if d=='R'else-1,inverse[int(z)])
reach={74};todo=[74]
for q in todo:
 for b in(0,1):
  z=T[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
out=O/'pra248';out.mkdir(exist_ok=True)
for name,data in [('machine.native.tm',raw),('machine.tm',dense),('source.sites.json',src.read_bytes())]:
 p=out/name
 if p.exists():assert p.read_bytes()==data
 else:p.write_bytes(data)
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PRA248_RESEARCH_SOURCE_RUNTIME_STARTUP_CHECKED','states':248,'reachable_states':len(reach),'rows':496,'source_sha256':sha(src),'native_sha256':sha(native),'dense_sha256':hashlib.sha256(dense).hexdigest(),'source_metrics':e.s.metrics(e.s.tree(rows)),'source_review':str(review),'source_review_sha256':sha(review),'runtime':str(rtfile),'runtime_sha256':sha(rtfile),'cases_checked':5375,'runtime_base_gap':64,'startup_steps':boot['steps'],'startup_entry_ordinal':50,'startup_gap':77,'startup_complete_frame':candidate_frame,'startup_reference_path':boot['final_frame']['path'],'candidate_frame_reconstructed_and_checked':True,'startup_reference_sha256':sha(bootfile),'dense_native_identity':True,'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':248,'replacement':'Formula equality tag3 changed to2; term tags and implication unchanged; target10,bridge268; initial dummy2 is derivable equality reflexivity','prior_candidate_states':253,'state_saving':5,'target':10,'bridge':268,'formula_equality_tag':2,'scope':'Research validation only: exact source/CFG/command review, Python symbolic runtime, literal blank startup. No new kernel theorem or internal PA result.'}
report['calibration']=[{'path':str(p),'sha256':sha(p)} for p in [L/'pra-machine/pra-equation-tag2-recoding.json',L/'pra-machine/pra-equation-tag2-calibration.txt',L/'equality-seed/pra-tag2-independent-audit.json']]
(out/'artifact.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='startup_complete_frame'}),flush=True)

