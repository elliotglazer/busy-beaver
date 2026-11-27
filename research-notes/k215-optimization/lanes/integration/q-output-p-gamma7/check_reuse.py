"""Exact source-formula equality checks for the two reused Well exports."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
from source import source,HERE,W
START=time.monotonic();defs,meta=source();I=lambda a,b:('I',a,b)
PINS={'first_well':'6eb588042d36131086c992af5084fb110b512c8b63b5f5e3472e33b37ced67a7','output_well':'ad7850ed06a1ef299fe8a83d5cade302a6dc32e81d4fda43b1e3c40171d829e0'}
PAIRS={'first_well':('WA0','WA1'),'output_well':('W1','W0')}
rows=[]
for key,pin in PINS.items():
 path=W/('lanes/integration/q-output-p-gamma8/native-output-gamma8-first_well-certificate.json'if key=='first_well'else'lanes/integration/q-output-p-gamma0/native-output-gamma0-output_well-certificate.json');raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<3*1048576
 c=json.loads(raw);assert len(c['terms'])<50000
 @lru_cache(None)
 def parse(j):
  t=c['terms'][j]
  if t[0]=='NUM':assert t[1]==1;return ('F',)
  if t[0]in('R','E'):return (t[0],c['terms'][t[1]][1],c['terms'][t[2]][1])
  if t[0]=='I':return ('I',parse(t[1]),parse(t[2]))
  assert t[0]=='Q';return ('Q',c['terms'][t[1]][1],parse(t[2]))
 a,b=PAIRS[key];root=c['templates'][-1];assert root['name']==c['roots'][0]and not root['parameters']and not root['guards']
 assert parse(root['output'])==I(defs[a],defs[b])
 rows.append({'key':key,'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'export':root['name'],'exact_endpoints':[a,b]})
r={'status':'EXACT_REUSABLE_EXPORT_FORMULAS_MATCH','intake_sha256':meta['intake_sha256'],'parents':rows,'seconds':time.monotonic()-START,'scope':'Exact identity only. Final consumer must replay every actual parent before CALL. No alpha assertion or numerical renaming used.'}
with (HERE/'reuse-preflight.json').open('x',encoding='utf-8')as f:json.dump(r,f,indent=2);f.write('\n')
print(json.dumps({'status':r['status'],'parents':len(rows),'seconds':r['seconds']}))
