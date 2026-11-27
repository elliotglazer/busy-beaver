"""Exact source-formula equality checks for the seven reused Gamma8 exports."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
from source import source,HERE,W
START=time.monotonic();defs,meta=source();I=lambda a,b:('I',a,b)
PINS={'out_forward':'a7aacaa2262151b10989ba8f39995b862e1b1a538b93e7aa46784d81819ed6d6','out_reverse':'651d72eecfa2391be9ba163127e255ef5e0a21b4c7788d395fddf050935aa808','source_forward':'5d9b5fd8f8a1677a40f23832d8e87114361550d0fe17276424a70d085afd22f6','source_reverse':'d51fff6045ec6c6f5d1fea7bb0543fa59c091392866ee8d72761ac98b575a135','first_well':'6eb588042d36131086c992af5084fb110b512c8b63b5f5e3472e33b37ced67a7','second_well':'cd47193f0dc5a7c4bf6502f650409500620722f291ab9b542cb1972128cdc800','output_well':'428647b2b9c3472a61e9d6023a2a9e780c843ef793b4421314484d4d78db228e'}
PAIRS={'out_forward':('AO0','AO1'),'out_reverse':('AO1','AO0'),'source_forward':('AS0','AS1'),'source_reverse':('AS1','AS0'),'first_well':('WA0','WA1'),'second_well':('WB0','WB1'),'output_well':('W1','W0')}
rows=[]
for key,pin in PINS.items():
 path=W/('lanes/integration/q-output-p-gamma8/native-output-gamma8-'+key+'-certificate.json');raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<3*1048576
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
