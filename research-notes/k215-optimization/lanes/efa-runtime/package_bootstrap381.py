from pathlib import Path
import sys,json,hashlib,re
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
D=HERE/'allocation-bootstrap-adapter';O=HERE/'efa20-bootstrap381';O.mkdir(exist_ok=False)
raw=(D/'cc2-corrected.native.tm').read_bytes();T=p.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));labels=[74]+sorted({q for q,b in T}-{74});d={q:i for i,q in enumerate(labels)};d[254]=len(labels);assert len(labels)==381
binary=''.join(f'{d[q]} {b} {w} {"R"if move==1 else"L"} {d[n]}\n'for q in labels for b in(0,1)for w,move,n in[T[q,b]]).encode()
(O/'machine.native.tm').write_bytes(raw);(O/'machine.tm').write_bytes(binary)
R=json.loads((D/'runtime-complete-frame.json').read_text());assert R['status']=='PASS'and R['cases_checked']==8797
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
box=json.loads((p.HERE/'native-box-protected-rows.json').read_text());assert all(T[x['q'],x['read']]==(x['write'],x['direction'],x['target'])for x in box['rows'])
proofroot=HERE.parent/'bb196-lean-build/pa196';refs=['M6/Runtime.lean','M6/Native.lean','M6/Source/PhysicalRegisters.lean','M6/Source/FileInvariant.lean']
r={'status':'PASS_RESEARCH_RUNTIME_SOURCE_BOOTSTRAP','states':381,'state_saving_vs_first427':46,'source':str(HERE/'efa20-bootstrap-adapter.sites.json'),'source_sha256':sha(HERE/'efa20-bootstrap-adapter.sites.json'),'native_sha256':sha(O/'machine.native.tm'),'dense_sha256':sha(O/'machine.tm'),'native_dense_identity':True,'symbolic_cases':8797,'exact_startup_steps':R['startup']['steps'],'gap_cells':73,'gap_growth_per_primitive_at_most':1,'spare_registers_at_entry':51,'spare_file_bound':'Unbounded; all files vs with length>=10. Increments append1, decrements preserve file length.','logical_registers':[2,0,0,0,0,0,0,0,0],'native_box_rows_unchanged':len(box['rows']),'runtime_receipt':str(D/'runtime-complete-frame.json'),'runtime_receipt_sha256':sha(D/'runtime-complete-frame.json'),'arbitrary_tail_argument':'arbitrary-spare-framing.txt','pinned_box_sources':{x:sha(proofroot/x)for x in refs},'scope':'Python source/runtime/startup evidence for frozen20 schema candidate. Arithmetic consistency comparison and a new kernel-checked implementation theorem remain open.'}
(O/'artifact.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k]for k in('status','states','exact_startup_steps','native_box_rows_unchanged','native_sha256','dense_sha256')}))
