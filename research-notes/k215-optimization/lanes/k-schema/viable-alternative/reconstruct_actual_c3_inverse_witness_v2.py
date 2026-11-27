"""C3 coordinate reconstruction with proof-neutral metadata in a pinned sidecar."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,time
H=Path(__file__).resolve().parent;START=time.monotonic();p=H/'reconstruct_actual_c3_inverse_witness.py'
rawp=p.read_bytes();env={'__file__':str(p)};exec(compile(rawp.decode().split('reader=H/')[0],str(p),'exec'),env)
cert=env['cert'];terms=cert['terms'];full=(json.dumps(cert,separators=(',',':'))+'\n').encode()
logical=lambda c:hashlib.sha256(json.dumps({k:c[k]for k in('terms','templates','roots','definitions')},separators=(',',':')).encode()).hexdigest()
logical_pin=logical(cert);name_map=cert.pop('descendant_name_map');old=env['old'];generic=env['generic'];expected={s['name']:'c3_'+s['name']for s in old['templates']if s['name']not in generic};assert name_map==expected and len(name_map)==53
side={'format':'c3-coordinate-source-intake-v1','source_witness_sha256':env['OP'],'generic_parent_sha256':env['PP'],'draft_generator_sha256':hashlib.sha256(rawp).hexdigest(),'coordinate_transpositions':cert['coordinate_transpositions'],'descendant_name_map':name_map,'template_indices_unchanged':list(range(148)),'term_indices_unchanged':True,'logical_content_sha256':logical_pin,'over_cap_draft_bytes':len(full),'over_cap_draft_sha256':hashlib.sha256(full).hexdigest(),'over_cap_draft_written':False,'metadata_only_change':'The redundant name-map dictionary is held in this sidecar; every term, template, proof row, guard, root and definition is unchanged.'}
side_raw=(json.dumps(side,separators=(',',':'))+'\n').encode();sidepin=hashlib.sha256(side_raw).hexdigest();cert['descendant_name_prefix']='c3_';cert['source_intake_sha256']=sidepin
assert logical(cert)==logical_pin and len(cert['templates'])==148 and len(terms)<50000
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';r={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),r);done,sizes,depths,counts=r['ns']['replay'](cert)
root=cert['roots'][0];sc=done[root];assert not sc['parameters']and not sc['guards']
for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
for path,data in[(H/'c3-whole-witness-coordinate-source-intake.json',side_raw),(H/'native-c3-whole-witness-coordinate-certificate.json',raw)]:
 with path.open('xb')as f:f.write(data)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_COORDINATE_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'sidecar_sha256':sidepin,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'terms':len(terms),'templates':len(done),'unchanged_generic_templates':95,'rebuilt_source_templates':53,'rebuilt_rows':sum(len(s['proof'])for s in cert['templates'][95:]),'root':root,'root_rows':len(sc['proof']),'root_literal_guards':len(sc['disequalities']),'logical_content_sha256':logical_pin,'old_definition_fields':cert['definitions'],'tree_nodes':sizes[root],'tree_depth':depths[root],'seconds':time.monotonic()-START,'scope':'One actual typed inverse witness at free X17/Y19/f21, same bound graph23/support24, under the permuted old EC/Bij premise. No canonical antecedent conversion, output P/U/Bij/graph hygiene, C3 or X0 closure.'}
with(H/'native-c3-whole-witness-coordinate-generation.json').open('x')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
