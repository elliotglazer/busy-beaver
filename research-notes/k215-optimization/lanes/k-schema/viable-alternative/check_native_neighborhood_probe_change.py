"""Bounded producer checks for the generic neighborhood probe bridge."""
from pathlib import Path
from collections import Counter
import copy,hashlib,json
H=Path(__file__).resolve().parent
p=H/'native-neighborhood-probe-change-certificate.json';CP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
assert hashlib.sha256(p.read_bytes()).hexdigest()==CP;C=json.loads(p.read_text())
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
ts=C['terms'];pool={tuple(t):i for i,t in enumerate(ts)};op=lambda k,a,b:pool[k,a,b];I=lambda a,b:op('I',a,b);Q=lambda a,b:op('Q',a,b);R=lambda a,b:op('R',a,b);N=lambda a:I(a,pool['NUM',1]);And=lambda a,b:N(I(a,N(b)));iff=lambda a,b:And(I(a,b),I(b,a))
x=pool['VAR','probeChange','x'];y=pool['VAR','probeChange','y'];old=pool['NUM',100];new=pool['NUM',4096]
nb=lambda p:And(Q(p,iff(R(x,p),R(y,p))),Q(p,iff(R(p,x),R(p,y))))
assert C['definitions']=={'old_probe':old,'new_probe':new,'endpoint_x':x,'endpoint_y':y,'Nb100':nb(old),'Nb4096':nb(new)}
guards={frozenset(v) for v in [(x,old),(x,new),(y,old),(y,new),(old,new)]}
for sc,goal in zip(C['templates'][-2:],[I(nb(old),nb(new)),I(nb(new),nb(old))]):
 assert sc['parameters']==[x,y] and sc['output']==goal and sc['guards']==[]
 assert {frozenset(p) for p in sc['disequalities']}==guards and len(sc['disequalities'])==5
 assert all(r['rule'] not in ('GATE','CODE_ALIAS_R00','HYP') for r in sc['proof'])
done,sizes,depths,counts=replay(C)
negative=[]
for ridx in [-2,-1]:
 for gidx in range(5):
  b=copy.deepcopy(C);del b['templates'][ridx]['disequalities'][gidx]
  try:replay(b)
  except (AssertionError,KeyError,IndexError,ValueError):negative.append('guard_'+str(ridx)+'_'+str(gidx))
  else:raise AssertionError((ridx,gidx))
for mode in ['wrong_endpoint','wrong_GEN','open_HYP','self_MP']:
 b=copy.deepcopy(C);sc=b['templates'][-2]
 if mode=='wrong_endpoint':sc['output']=I(nb(new),nb(old))
 elif mode=='wrong_GEN':
  rr=next(r for r in sc['proof'] if r['rule']=='GEN');rr['args'][0]=old if rr['args'][0]==new else new
 elif mode=='open_HYP':sc['proof'][0]['rule']='HYP'
 else:
  j,r=next((j,r) for j,r in enumerate(sc['proof']) if r['rule']=='MP');r['args'][0]=j
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'certificate_sha256':CP,'status':'PRODUCER_GENERIC_PROBE_CHECK_PASS','negative_controls':negative,'rules':{s['name']:dict(Counter(r['rule'] for r in s['proof'])) for s in C['templates'][-2:]},'no_endpoint_disequality_required':True,'scope':'Generic finite native proof supplier pending independent review; not full definition alpha conversion.'}
p=H/'native-neighborhood-probe-change-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
