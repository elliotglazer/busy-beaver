"""Bounded source-identity and negative checks for actual rebuilt row31 NoApp conversion."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import json,copy,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
def read(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
CP='750dcf9fd4c7b0857528ed09a1c539717c85053e0d9caa574b9e6fbf5e1c751c'
C=read(H/'native-row31-noapp-hygienic-certificate.json',CP)
P=read(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
old=read(M/'native-empty-supported-row-certificate.json','abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b')
new=read(H/'supported-definition-block-v1.json','9b64826ed2c0740d59a9d8cb938f51f5dd06cd98d6762f9009c87f77f273743c')
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']

START=time.monotonic()
def check(c):
 assert time.monotonic()-START<25
 assert c['templates'][:97]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==99
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 def importroot(src,r):
  # Independent free-position reconstruction; never rewrite formula NUM1.
  # No source binder31 exists, so the selected free row substitution is safe.
  st=src['terms']
  @lru_cache(None)
  def go(j,bound3=False):
   t=st[j]
   if t[0]=='NUM':assert t[1]==1;return pool[tuple(t)]
   if t[0]=='I':return pool['I',go(t[1],bound3),go(t[2],bound3)]
   if t[0]=='R':
    labels=[st[k][1] for k in t[1:]]
    labels=[31 if x==3 and not bound3 else x for x in labels]
    return pool['R',*[pool['NUM',x] for x in labels]]
   assert t[0]=='Q' and st[t[1]][0]=='NUM';z=st[t[1]][1];assert z!=31
   return pool['Q',pool['NUM',z],go(t[2],bound3 or z==3)]
  return go(r)
 a=importroot(old,old['definitions']['NoApp']);b=importroot(new,new['roots']['NoApp_row'])
 assert c['definitions']=={'old_NoApp':a,'new_NoApp':b}
 assert [s['output'] for s in c['templates'][-2:]]==[pool['I',a,b],pool['I',b,a]]
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':return frozenset(ts[k][1] for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 assert fv(a)==fv(b)=={1,31}
 guards=[]
 for sc in c['templates'][-2:]:
  assert not(sc['parameters'] or sc['guards'])
  assert len(sc['disequalities'])==103
  pairs=[]
  for x,y in sc['disequalities']:
   assert ts[x][0]==ts[y][0]=='NUM' and type(ts[x][1])is int and type(ts[y][1])is int and ts[x][1]!=ts[y][1]
   pairs.append(tuple(sorted((ts[x][1],ts[y][1]))))
  assert len(set(pairs))==103;guards.append(sorted(pairs))
  assert all(r['rule'] not in ('HYP','GATE','CODE_ALIAS_R00') for r in sc['proof'])
 assert guards[0]==guards[1]
 done,sizes,depths,counts=replay(c)
 return {'guard_pairs':guards[0],'roots':{s['name']:{'rows':len(s['proof']),'rules':dict(Counter(r['rule'] for r in s['proof'])),'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in c['templates'][-2:]}}
result=check(C);negative=[]
for mode in ('wrong_old_source','wrong_new_source','reverse_endpoint','wrong_GEN','wrong_probe_call','open_HYP','self_MP','wrong_free_row','capture_row'):
 c=copy.deepcopy(C);s=c['templates'][-2];ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 if mode=='wrong_old_source':c['definitions']['old_NoApp']=c['definitions']['new_NoApp']
 elif mode=='wrong_new_source':c['definitions']['new_NoApp']=c['definitions']['old_NoApp']
 elif mode=='reverse_endpoint':s['output']=c['templates'][-1]['output']
 elif mode=='wrong_GEN':
  r=next(r for r in s['proof'] if r['rule']=='GEN');r['args'][0]=pool['NUM',4096] if r['args'][0]!=pool['NUM',4096] else pool['NUM',100]
 elif mode=='wrong_probe_call':
  r=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode in ('wrong_free_row','capture_row'):ts[pool['NUM',31]]=['NUM',32 if mode=='wrong_free_row' else 17]
 else:
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(c)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
for idx in (0,1,15,30,45,60,75,90,100,102):
 c=copy.deepcopy(C);del c['templates'][-2]['disequalities'][idx]
 try:replay(c)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('missing_guard_'+str(idx))
 else:raise AssertionError(idx)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ROW31_NOAPP_SOURCE_AND_NEGATIVE_CHECKS_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'scope':'Actual fully rebuilt concrete free-row31 NoApp conversion only; no free-coordinate relabeling or entire P/U/X0 theorem conversion.'}
p=H/'native-row31-noapp-hygienic-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'negative_count':len(negative),'guard_count':len(result['guard_pairs']),'roots':result['roots']},indent=2))
