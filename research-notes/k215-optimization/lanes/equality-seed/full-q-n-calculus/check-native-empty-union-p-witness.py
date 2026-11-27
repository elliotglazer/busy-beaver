"""Small author self-checks of the concrete typed union witness."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;p=H/'native-empty-union-p-witness-certificate.json'
PIN='0f6f000fb40060638627d75e5e5f35b8c838ce16a6e99d61cfa5428041639828'
assert hashlib.sha256(p.read_bytes()).hexdigest()==PIN
C=json.loads(p.read_text());s=C['templates'][-1];terms=C['terms'];defs=C['definitions']
ix={tuple(t):i for i,t in enumerate(terms)}
def T(k,*a):return ix[(k,*a)]
def I(a,b):return T('I',a,b)
def N(a):return I(a,T('NUM',1))
def Q(x,a):return T('Q',x,a)
def EX(x,a):return N(Q(x,N(a)))
assert s['output']==I(defs['NoApp_empty3'],I(defs['TypedSource'],EX(T('NUM',42),defs['WitnessBody'])))
assert s['parameters']==s['guards']==[]
for a,b in s['disequalities']:assert terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1]
h5=[tuple(terms[i][1] for i in r['args']) for r in s['proof'] if r['rule']=='H5']
assert sorted(h5)==[(42,40),(43,41)]
reader=H/'review_native_r00_erasure.py';body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay'];done,sizes,depths,counts=replay(C)
negative=[]
for mode in ('missing_empty','missing_typed_source','wrong_row_H5','wrong_support_H5','omitted_guard','wrong_P_in_witness','wrong_existential_row','wrong_existential_support','circular_MP','open_HYP'):
 bad=copy.deepcopy(C);ss=bad['templates'][-1];pool={tuple(t):i for i,t in enumerate(bad['terms'])}
 def add(k,*a):
  t=(k,*a)
  if t not in pool:pool[t]=len(bad['terms']);bad['terms'].append(list(t))
  return pool[t]
 def rr(i,old,new):
  if i==old:return new
  t=bad['terms'][i]
  return add(t[0],rr(t[1],old,new),rr(t[2],old,new)) if t[0] in ('I','Q','R','E') else i
 if mode=='missing_empty':ss['output']=terms[s['output']][2]
 elif mode=='missing_typed_source':ss['output']=add('I',defs['NoApp_empty3'],terms[terms[s['output']][2]][2])
 elif mode in ('wrong_row_H5','wrong_support_H5'):
  first=42 if mode=='wrong_row_H5' else 43
  r=next(r for r in ss['proof'] if r['rule']=='H5' and terms[r['args'][0]]==['NUM',first]);r['args'].reverse()
 elif mode=='omitted_guard':ss['disequalities']=ss['disequalities'][1:]
 elif mode=='wrong_P_in_witness':ss['output']=rr(ss['output'],defs['P_witness42'],defs['P_source40'])
 elif mode in ('wrong_existential_row','wrong_existential_support'):
  a=42 if mode=='wrong_existential_row' else 43;b=43 if a==42 else 42
  ss['output']=rr(ss['output'],T('NUM',a),T('NUM',b))
 elif mode=='circular_MP':
  j=next(j for j,r in enumerate(ss['proof']) if r['rule']=='MP');ss['proof'][j]['args'][0]=j
 else:ss['proof'][0]['rule']='HYP'
 for j,t in enumerate(bad['terms']):
  if t[0] in ('I','Q','R','E'):assert 0<=t[1]<j and 0<=t[2]<j
 try:replay(bad)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'AUTHOR_SOURCE_REPLAY_AND_NEGATIVES_PASS','certificate_sha256':PIN,
 'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'root_rows':len(s['proof']),
 'direct_H5_arguments':h5,'new_rules':dict(Counter(r['rule'] for r in s['proof'])),'negative_controls_with_valid_term_pools':negative,
 'scope':'Self-check, independent review pending. No numerical proof or final U theorem claimed.'}
out=H/'native-empty-union-p-witness-negatives.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
