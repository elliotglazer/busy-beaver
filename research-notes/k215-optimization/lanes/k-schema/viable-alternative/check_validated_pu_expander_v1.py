from pathlib import Path
from datetime import datetime,timezone
import importlib.util,hashlib,json
H=Path(__file__).resolve().parent;p=H/'validated_pu_expander_v1.py'
s=importlib.util.spec_from_file_location('safe_pu_test',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
C=json.loads((H/'pu-definition-block-v1.json').read_text())
assert hashlib.sha256((H/'pu-definition-block-v1.json').read_bytes()).hexdigest()=='576220ca82806a43fd7e237924b2524ba83d948b922b7af66823217df86d3d56'
e=m.ValidatedPUExpander([1,3,4,11,12],probe=4096,node_cap=25000,seconds=5);R=(3,4);B=(11,12)
roots={'P0_bound11':e.P0(B),'P_row3':e.P(R),'PDomain_row3support4':e.PDomain(R),'U_row3':e.U(R),'UDomain_row3support4':e.UDomain(R)}
assert e.terms==C['terms'] and roots==C['roots']
negative=[]
for label,value in [('bool',True),('float',4096.5),('integer_float',4096.0),('zero',0),('negative',-2),('string','4096'),('none',None)]:
 for field in ('probe','domain_parameter','free_labels','method_label'):
  try:
   if field=='free_labels':m.ValidatedPUExpander([1,value])
   elif field=='method_label':e.Nb(value,1)
   else:m.ValidatedPUExpander([1,3,4],**{field:value})
  except (ValueError,TypeError):negative.append(field+'_'+label)
  else:raise AssertionError((field,value))
for field,value in [('node_cap',True),('depth_cap',3.5),('seconds',False),('seconds',float('inf')),('seconds',float('nan'))]:
 try:m.ValidatedPUExpander([1,3,4],**{field:value})
 except ValueError:negative.append(field+'_'+str(value))
 else:raise AssertionError((field,value))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'VALIDATED_PU_WRAPPER_PASS','wrapper_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'accepted_saved_definitions_unchanged':True,'reproduced_term_nodes':len(e.terms),'negative_controls':negative,'scope':'Input validation wrapper only; prior definition/proof review scopes unchanged.'}
out=H/'validated-pu-wrapper-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
