from pathlib import Path
import json,time,hashlib
from gamma10_staged_common import setup,HERE,W
start=time.monotonic();g=setup(start)
pins={
 'out_forward':('AO0','AO1','69bc35d069faad70e0098c4ceba01a26bba50e83f3505a20e8bae52cd88e9b60'),
 'out_reverse':('AO1','AO0','a5eaadc75df3f36f75bc033fe843ff788a8c96884a040b4b953e4f96e9294d14'),
 'source_forward':('AS0','AS1','fe463734bbabdd3095e13d7d14908d5e8584b622496b4c82c4eb5a0cf8d2f6c8'),
 'source_reverse':('AS1','AS0','de9d55042acbde0f00352866084cdf7a2d3d34814cef3671f08d6bb88489155e')}
for k,(a,b,pin)in pins.items():
 p=W/('lanes/integration/q-gamma8-complete/native-gamma8-'+k+'-certificate.json')
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 c=json.loads(raw);assert len(c['terms'])<50000
 assert g['parse'](c,c['templates'][-1]['output'])==g['astI'](g[a],g[b])
r={'status':'EXACT_GAMMA10_SOURCE_AND_REUSE_PASS','filter_roles':g['filter_roles'],'reused_App_endpoints_checked':list(pins),'seconds':time.monotonic()-start,'scope':'Source-only; no proof replay.'}
p=HERE/'source-intake.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps(r,indent=2))
