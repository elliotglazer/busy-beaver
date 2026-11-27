from pathlib import Path
import sys,json,hashlib,datetime
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as b
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=L/'integration/q195/q-binary-unguarded.sites.json';run=HERE/'unguarded-normalized122';native=run/'candidate.native.tm'
assert sha(source)=='9ce76bc3a739a7e655d5bcccf7646085fba8ad7f3049b4c13f5161afb7d67b33'
assert sha(native)=='3a4b850342494d2670744e0e57d9ee0109b9a1d732f2dcf01c2b365f0bf86699'
rt=json.loads((run/'runtime64.json').read_text());st=json.loads((run/'startup.json').read_text())
assert rt['status']=='PASS' and rt['cases_checked']==rt['expected_cases']==3358 and not rt['failures']and not rt['native_box_mismatches']
assert st['status']=='PASS_FRESH_BINARY_BLANK_STARTUP' and st['no_prior_AX_execution']
for r in(rt,st):assert r['source_sha256']==sha(source)and r['table_sha256']==sha(native)
assert st['steps']==128654 and st['native_root']==84 and st['head']==-2
f=st['final_frame'];rows=json.loads(source.read_text());assert f['site']==50 and f['path']==rows[50][0]and f['op']==rows[50][1:]
assert f['left']==[-1]and f['gap_marker']==77 and f['logical_registers']==[4,0,0,0,0,0,0,0,0]
right=[int(v)for v in f['path']]+[0]*(77-len(f['path']))+[1]
for v in f['physical_file']:right += [0]+[1]*(v+1)
assert sorted({-1}|{i for i,v in enumerate(right)if v})==f['relative_ones']
raw=native.read_bytes();T=b.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'))
labels=[74]+sorted({q for q,bit in T}-{74});assert len(labels)==195 and 254 not in labels
assert set(T)=={(q,bit)for q in labels for bit in(0,1)}
m={q:i for i,q in enumerate(labels)};m[254]=195;inv={v:k for k,v in m.items()}
dense=''.join(f'{m[q]} {bit} {w} {"R"if d==1 else"L"} {m[z]}\n'for q in labels for bit in(0,1)for w,d,z in[T[q,bit]]).encode()
for line in dense.decode().splitlines():
 q,bit,w,d,z=line.split();assert T[inv[int(q)],int(bit)]==(int(w),1 if d=='R'else-1,inv[int(z)])
reach={74};todo=[74]
for q in todo:
 for bit in(0,1):
  z=T[q,bit][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
assert reach==set(labels)
parent=L/'q-machine/binary-unguarded-allocation/candidate.native.tm';pr=b.b.read_table(parent.read_bytes().replace(b'#! start 74\n',b'#! start 0\n'))
fold=HERE/'unguarded-529-535-0-552/candidate.native.tm';ft=b.b.read_table(fold.read_bytes().replace(b'#! start 74\n',b'#! start 0\n'))
rep=lambda q:529 if q==535 else q
expected={(q,bit):(w,d,rep(z))for(q,bit),(w,d,z)in pr.items()if q!=535};expected[529,0]=(0,-1,552);assert expected==ft
rep=lambda q:122 if q==139 else q
expected={(q,bit):(w,d,rep(z))for(q,bit),(w,d,z)in ft.items()if q!=139};expected[122,0]=(0,1,45);assert expected==T
out=HERE/'q195-binary-unguarded';out.mkdir(exist_ok=True)
def write_once(p,data):
 if p.exists():assert p.read_bytes()==data
 else:p.write_bytes(data)
write_once(out/'machine.native.tm',raw);write_once(out/'machine.tm',dense);write_once(out/'source.sites.json',source.read_bytes())
refs=[source,L/'integration/q195/unguarded_binary_q.py',L/'integration/q195/q-binary-unguarded-result.json',L/'integration/q195/unguarded-binary-q-calibration.txt',L/'physical-folds/q195-binary-unguarded-audit.txt',L/'physical-folds/q-binary-formula-audit.txt',L/'q-machine/binary-formula-n-source.json',L/'q-machine/binary_formula_n.py',L/'q-machine/q198-prefix_seed_n/artifact.json',parent,L/'q-machine/binary-unguarded-allocation/allocation.json',fold,HERE/'unguarded-context-fold-result.json',run/'patch.json',run/'runtime64.json',run/'startup.json',L/'pra-machine/check_pra_runtime64.py',L/'formula-encoding/pa196-backend/runtime_footprint.py',HERE/'check_q195_startup.py']
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'RESEARCH_GROUND_N_CONSISTENCY_SOURCE_RUNTIME_STARTUP_CHECKED','states':195,'symbols':2,'rows':390,'reachable_states':195,'dense_start':0,'dense_halt':195,'native_start':74,'native_halt':254,'initial_tape':'all zero','source_sha256':sha(source),'native_sha256':sha(native),'dense_sha256':hashlib.sha256(dense).hexdigest(),'source_metrics':b.s.metrics(b.s.tree(rows)),'dense_native_bijective_identity':True,'source_contract':{'underlying_calculus':'Classical implicational ground N presentation equiconsistent with Robinson Q by the separately reviewed conventional comparison','implication':'2*Cantor(a,b)','equality':'2*Cantor(a,b)+3','term_constructor':'Cantor(a,b)+1','native_goal':1,'seed':3,'N1_unconditional':True,'stack_heads_before_saved_top':7,'retained_command_identities':19,'POP_shifts':9,'PUSH_shifts':7,'DISCARD_shifts':8},'native_changes':[{'parent_sha256':sha(parent),'result_sha256':sha(fold),'merge':{'535':529},'replacement_row':[529,0,0,-1,552],'description':'Use existing backward selector552 to distinguish the two decoder-prefix contexts.'},{'parent_sha256':sha(fold),'result_sha256':sha(native),'merge':{'139':122},'replacement_row':[122,0,0,1,45],'description':'Make retained122 a context-independent CD5 entry; its former CD1 role is absent.'}],'runtime':{'receipt':str(run/'runtime64.json'),'sha256':sha(run/'runtime64.json'),'cases':3358,'base_gap':64,'arbitrary_additional_gap':True,'native_box_mismatches':[]},'startup':{'receipt':str(run/'startup.json'),'sha256':sha(run/'startup.json'),'steps':128654,'entry_ordinal':50,'native_root':84,'head':-2,'gap':77,'path':f['path'],'physical_fields':len(f['physical_file']),'logical_registers':f['logical_registers'],'no_prior_AX_execution':True,'complete_candidate_frame_reconstructed':True},'references':[{'path':str(p),'sha256':sha(p)}for p in refs],'scope':'Conventional ground-N consistency research candidate, with reviewed finite-refutation calibration and Python source/runtime/fresh-startup evidence. No new kernel theorem, internal PA certificate, or unprovability/independence claim over Q+I-Delta-0+Omega1. Q198 and other accepted packages remain unchanged.'}
write_once(out/'artifact.json',(json.dumps(r,indent=2)+'\n').encode())
print(json.dumps({k:r[k]for k in['status','states','source_sha256','native_sha256','dense_sha256','source_metrics','startup']},indent=2))
