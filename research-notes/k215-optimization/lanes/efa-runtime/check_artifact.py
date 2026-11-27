from pathlib import Path
import json,sys,hashlib,re
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
base=HERE.parent/'efa-machine/efa-sum-optimized.sites.json';src=HERE/'efa20-pa-prefix.sites.json';out=HERE/'efa20-literal'
brows=json.loads(base.read_text());rows=json.loads(src.read_text());offset=25;end=offset+len(brows)
assert [r[1:]for r in rows[offset:end]]==[r[1:]for r in brows]
g=p.s.graph_intervals(brows);gn=p.s.graph_intervals(rows);assert gn==p.s.graph_arithmetic(rows)[0]
assert gn[end]==[['identity'],[offset]]
for i,(effect,dest)in enumerate(g):
 eff,targets=gn[i+offset]
 assert effect==eff
 assert [offset if j==end else j for j in targets]==[j+offset for j in dest]
 assert all(offset<=j<=end for j in targets)
entry='1'+'0'*63;matches=[i for i,r in enumerate(rows)if entry.startswith(r[0])];assert matches==[offset]
raw=(out/'machine.native.tm').read_bytes();start=int(raw.splitlines()[0][9:]);T=p.b.read_table(re.sub(rb'#! start \d+\n',b'#! start 0\n',raw,count=1));labels=[start]+sorted({q for q,b in T}-{start});dense={q:i for i,q in enumerate(labels)};dense[254]=len(labels)
binary=''.join(f'{dense[q]} {b} {w} {"R"if d==1 else"L"} {dense[n]}\n'for q in labels for b in(0,1)for w,d,n in[T[q,b]]).encode();assert binary==(out/'machine.tm').read_bytes();assert len(labels)==427
rt=json.loads((out/'runtime.json').read_text());assert rt['status']=='PASS'and rt['cases_checked']==rt['expected_cases']==8735 and rt['startup_status']=='EXACT_FRAME_PASS';assert rt['source_sha256']==sha(src)and rt['table_sha256']==sha(out/'machine.native.tm')
result={'status':'PASS_RESEARCH_RUNTIME_AND_SOURCE_BINDING','frozen20_source':str(base),'frozen20_source_sha256':sha(base),'runtime_source':str(src),'runtime_source_sha256':sha(src),'runtime_source_metrics':p.s.metrics(p.s.tree(rows)),'states':427,'symbols':2,'native_start':start,'native_halt':254,'dense_start':0,'dense_halt':427,'native_sha256':sha(out/'machine.native.tm'),'dense_sha256':sha(out/'machine.tm'),'native_dense_identity':True,'exact_original_instruction_word':True,'original_instruction_occurrences':len(brows),'unchanged_C0_driver_scope':'Original control-flow effects and targets preserved after offset25; three wraparound edges pass through one checked identity continuation.','identity_trampoline':end,'unreachable_PA_prefix_occurrences':offset,'initial_C0_ordinal':0,'initial_wrapped_ordinal':offset,'initial_source_frame':entry,'logical_registers':[2,0,0,0,0,0,0,0,0],'symbolic_runtime_cases':8735,'startup_steps':rt['startup']['steps'],'frame_gap':64,'maximum_extra_gap':rt['max_extra'],'native_box_rows_unchanged':True,'runtime_receipt_sha256':sha(out/'runtime.json'),'source_verifier_sha256':sha(Path(__file__)),'open_obligations':['Frozen20 arithmetic proof-system equiconsistency/completeness calibration remains owned by the EFA lane.','Python source/runtime/startup checks are not a new kernel-checked Lean/Rocq theorem.','No state-minimality or record claim.'],'reused_pins':{'allocator':sha(HERE.parent/'integration/allocate_pa196.py'),'engine_filter':sha(HERE.parent/'physical-folds/pa196-normalized-runtime-rows.json'),'counter_initializer':sha(HERE.parent/'pra-machine/counter_initializer_block.py'),'PA_source':sha(p.HERE/'sites196.json')}}
(out/'artifact.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k]for k in('status','states','symbolic_runtime_cases','startup_steps','native_dense_identity','runtime_source_sha256','native_sha256','dense_sha256')}))
