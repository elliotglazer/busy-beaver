"""Small negative and exact-substitution controls for the size analyzer."""
import copy, hashlib, importlib.util, json
from pathlib import Path
from datetime import datetime,timezone
H=Path(__file__).resolve().parent
p=H/'measure-native-template-size.py'
spec=importlib.util.spec_from_file_location('sizes',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
a=json.loads((m.ROOT/'lanes/k-schema/viable-alternative/native-exists-elim-certificate.json').read_text())
negatives=[]
for mode in ['forward_call','foreign_actual','fake_guard','missing_freshness','wrong_call_output','bad_mp','future_gen','structural_formal']:
 b=copy.deepcopy(a)
 if mode=='forward_call':b['templates'][1]['proof'][0]['args'][0]=b['templates'][-1]['name']
 elif mode=='foreign_actual':
  s=b['templates'][-1];row=next(r for r in s['proof'] if r['rule']=='CALL');row['args'][1][0]=0
 elif mode=='fake_guard':
  row=next(r for s in b['templates'] for r in s['proof'] if r['rule']=='R8');row['args'][4]=['path','LLLLLLLL']
 elif mode=='missing_freshness':
  s=next(s for s in b['templates'] if any(r['rule']=='GATE' for r in s['proof']));s['disequalities']=[]
 elif mode=='wrong_call_output':
  s=b['templates'][-1];row=next(r for r in s['proof'] if r['rule']=='CALL');row['formula']=s['parameters'][0]
 elif mode=='bad_mp':
  row=next(r for s in b['templates'] for r in s['proof'] if r['rule']=='MP');row['args'].reverse()
 elif mode=='future_gen':
  s=next(s for s in b['templates'] if any(r['rule']=='GEN' for r in s['proof']));j,row=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='GEN');row['args'][1]=j
 else:
  s=b['templates'][0];s['parameters'][0]=s['output']
 try:m.measure(b)
 except (AssertionError,KeyError,IndexError):negatives.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
# Exact prefix identity; the 79-template extension did not edit its parent.
c=json.loads((m.ROOT/'lanes/k-schema/viable-alternative/native-alpha-assembly-certificate.json').read_text())
assert c['terms'][:len(a['terms'])]==a['terms']
assert c['templates'][:len(a['templates'])]==a['templates']
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_SIZE_CONTROLS_PASS','analyzer_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'negative_controls_rejected':negatives,'synthetic_exact_substitution_cases':m.synthetic_profile_checks(),'prefix_identity':'76-template parent embedded bytewise as parsed terms/templates in 79-template extension','scope':'Controls for size and CALL structure, not a native semantic proof checker.'}
p=H/'native-template-size-controls.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))