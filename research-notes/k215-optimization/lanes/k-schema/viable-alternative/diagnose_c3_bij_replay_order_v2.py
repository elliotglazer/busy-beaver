"""Bounded adapter-only diagnosis of Bij saved-pool comparison order; no full child replay."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,sys,time
H=Path(__file__).resolve().parent;START=time.monotonic();OLD='cd11a44415779c088ce3853a6cee5a08b5eadbe7db401c112a3b871f3eac255a';NEW='270e8f992884d53c28f88343e1428e578e098296e667654d53dc74395c52439f';CP='267b024306e47db5502135372bd1c806657e519992e1294f20a7846477f993d5'
a=H/'build_native_c3_canonical_bij_input_linked.py';b=H/'build_native_c3_canonical_bij_input_linked_v2.py';assert hashlib.sha256(a.read_bytes()).hexdigest()==OLD and hashlib.sha256(b.read_bytes()).hexdigest()==NEW
old=a.read_text();new=b.read_text()
for fn in('load','callout','check','mp'):
 p=next(n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)and n.name==fn);q=next(n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)and n.name==fn);assert ast.dump(p,include_attributes=False)==ast.dump(q,include_attributes=False)
assert old.count("d,sz,dp,ct=replay(parents[k])")==new.count("d,sz,dp,ct=replay(parents[k])")==1
m='check(link)\nif MODE==';assert new.count(m)==1;first,rest=new.split(m);second=m+rest;second=second.split('report={')[0]
e={'__file__':str(b)};saved=sys.argv;sys.argv=[str(b),'--prepare'];exec(compile(first,str(b),'exec'),e)
C=json.loads((H/'native-c3-canonical-bij-input-linked-certificate.json').read_text());before=len(e['terms']);initial={k:C[k]==e['link'][k]for k in('parent_pins','parent_paths','exports','terms','definitions','full_x0_sha256','actual_witness_sha256','proof','output')};assert initial=={k:k!='terms'for k in initial}
assert before==1062 and len(C['terms'])==1080 and C['terms'][:before]==e['terms']
exec(compile(second,str(b),'exec'),e);sys.argv=saved
assert len(e['terms'])==1080 and e['raw']==(H/'native-c3-canonical-bij-input-linked-certificate.json').read_bytes()and hashlib.sha256(e['raw']).hexdigest()==CP
e['check'](C);assert set(e['replayed'])=={'adapter'}
roots={C['output']}
for r in C['proof']:
 roots.add(r['formula'])
 if r['rule']=='CALL':roots.update(r['args'])
def gather(z):
 if type(z)is int:roots.add(z)
 elif isinstance(z,dict):
  for v in z.values():gather(v)
 elif isinstance(z,list):
  for v in z:gather(v)
gather(C['definitions']);seen=set();todo=list(roots)
while todo:
 j=todo.pop()
 if j in seen:continue
 seen.add(j);t=C['terms'][j]
 if t[0]not in('NUM','VAR'):todo.extend(t[1:])
assert not(set(range(before,1080))&seen)
m1=json.loads((H/'native-c3-bij-remote-input-manifest.json').read_text());m2=json.loads((H/'native-c3-bij-remote-input-manifest-v2.json').read_text());k1=m1['entrypoint'];k2=m2['entrypoint'];assert{k:v for k,v in m1['files'].items()if k!=k1}=={k:v for k,v in m2['files'].items()if k!=k2}
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_METADATA_ORDER_REPAIR_DIAGNOSIS_PASS_NOT_FULL_REPLAY','old_entrypoint_sha256':OLD,'new_entrypoint_sha256':NEW,'certificate_sha256':CP,'initial_field_equalities':initial,'term_counts':{'before_negatives':before,'serialized':1080,'after_negatives':len(e['terms'])},'extra_suffix_terms':18,'suffix_unreachable_from_all_positive_rows_and_definitions':True,'source_rows_definitions_pins_paths_unchanged':True,'exact_regenerated_bytes_equal_saved_candidate':True,'unchanged_functions':['load','callout','check','mp'],'actual_native_replayed':e['replayed'],'negative_controls_reproduced':len(e['negative']),'proof_manifest_inputs_unchanged_except_entrypoint':True,'seconds':time.monotonic()-START,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'One adapter-only exact reproduction of the failure and repair. Four child libraries were NOT replayed together locally. Remote full mode remains required.'}
out=H/'c3-bij-replay-order-repair-diagnostic.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
