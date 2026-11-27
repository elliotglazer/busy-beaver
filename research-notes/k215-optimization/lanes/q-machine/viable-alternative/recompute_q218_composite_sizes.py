"""Bounded Q218 remeasurement; no expanded proof trees or big numeric terms."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import copy, hashlib, importlib.util, json
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
MT=ROOT/'lanes/logical-basis/bb195-metatheory'
def read_pin(path,pin):
 raw=path.read_bytes(); assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
libpin='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
recpin='b678a1d8bf5d020cb5424b77745d4d113dc2a63168b069423729bcee4b58cdb1'
lib=read_pin(MT/'native-r-only-library-q218.json',libpin)
rec=read_pin(MT/'outer-native-recipes-measurement.json',recpin)
# Count every endpoint from the original compact rows. Only tiny counts grow.
counts={}
for s in lib['templates']:
 rows=[]
 for r in s['proof']:
  op,args=r['rule'],r['args']
  if op=='CALL': val=counts[args[0]]
  elif op=='MP': val=1+sum(rows[i] for i in args)
  elif op=='GEN': val=1+rows[args[1]]
  else:
   assert op in {'H1','H2','H3','H4','H5','H6','SYM','GATE_Q218','R8'}
   val=1
  rows.append(val)
 counts[s['name']]=rows[s['endpoint']]
assert max(counts.values())==6303316
# Previously independently reviewed exact slot-profile analyzer, size-only use.
spec=importlib.util.spec_from_file_location('q218_size',MT/'measure-native-template-size.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
size_input=copy.deepcopy(lib)
for s in size_input['templates']:
 for r in s['proof']:
  if r['rule']=='GATE_Q218':r['rule']='GATE'
metrics=mod.measure(size_input)
meta={s['name']:s for s in metrics['templates']}
assert all(counts[k]==meta[k]['endpoint_tree_nodes'] for k in counts)
def add(*ps):
 out={}
 for p in ps:
  for k,v in p.items():out[k]=out.get(k,0)+v
 return out
def merge(*ps):
 out={}
 for p in ps:
  for k,v in p.items():out[k]=max(out.get(k,-1),v)
 return out
def prof(t):
 if t[0]=='VAR':return {t[1]:0}
 if t[0]=='NUM':return {'#literal':0}
 assert t[0] in {'I','Q','R','E'}
 return {k:d+1 for k,d in merge(prof(t[1]),prof(t[2])).items()}
outputs=[]
for r in rec['recipes']:
 costs=[];profile={}
 for row in r['rows']:
  op,args=row['rule'],row['args'];rp=prof(row['output'])
  if op=='CLOSED_HOLE':cost={args[0]:1}
  elif op=='CALL':
   _,name,actuals=args;m=meta[name];cost={'#':counts[name]}
   assert len(m['parameter_depths'])==len(actuals)
   for p,a in zip(m['parameter_depths'],actuals):
    if p['depth'] is not None:rp=merge(rp,{k:d+p['depth'] for k,d in prof(a).items()})
   if m['literal_constructor_depth'] is not None:rp=merge(rp,{'#literal':m['literal_constructor_depth']})
   rp=merge(rp,*(prof(a) for a in actuals))
  elif op=='MP':cost=add({'#':1},*(costs[i] for i in args))
  elif op=='GEN':cost=add({'#':1},costs[args[1]])
  else:assert op=='SYM';cost={'#':1}
  costs.append(cost);profile=merge(profile,rp)
 total=add(*(costs[i] for i in r['roots']))
 assert {k:v for k,v in total.items() if k!='#'}=={k:v for k,v in r['tree_cost'].items() if k!='#'}
 outputs.append({'name':r['name'],'tree_cost':total,'new_numeric_depth':max(profile.values())})
C0=max(r['tree_cost'].get('#',0) for r in outputs if not r['name'].startswith('Alpha'))
CA=max(r['tree_cost'].get('#',0) for r in outputs if r['name'].startswith('Alpha'))
summary={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_Q218_SIZE_RECOMPUTATION_PASS','library_sha256':libpin,'old_recipe_report_sha256':recpin,'templates':len(counts),'max_template_tree_nodes':max(counts.values()),'template_depth':metrics['safe_subset_d'],'C0_V_T':C0,'CA_Alpha':CA,'B0':C0+CA,'six_B0':6*(C0+CA),'outer_numeric_depth':max(r['new_numeric_depth'] for r in outputs),'recipes':outputs,'scope':'Exact compact size/profile recomputation. Uses separately checked unchanged interfaces; no new proof-kernel, literal runtime, or full-Q claim.'}
out=HERE/'q218-composite-size-recomputation.json'
assert not out.exists()
raw=(json.dumps(summary,indent=2)+'\n').encode();assert len(raw)<16384;out.write_bytes(raw)
print(json.dumps({k:v for k,v in summary.items() if k!='recipes'},indent=2))
print('receipt_sha256',hashlib.sha256(raw).hexdigest())
