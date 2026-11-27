"""Independent four-row AS-domain IRR extension replay."""
from pathlib import Path
from datetime import datetime,timezone
import ast,json,hashlib,copy
H=Path(__file__).resolve().parent; p=H/'review_native_r00_erasure.py';mod=ast.parse(p.read_text());body=[]
for s in mod.body:
 if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Tuple):break
 body.append(s)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env)
M=env['M'];parent=env['C'];filename='native-as-domain-irreflexivity-certificate.json';pin='cde5a8d709a520ddc1ee6794328197f55c19a9a2155a2187766db241edafcbaf';raw=(M/filename).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
C=json.loads(raw)
def check(c):
 assert c['format']=='native-as-domain-irreflexivity-r00-v1' and c['source_pin']==parent['source_pin']
 assert c['parent_certificate_sha256']=='e7734b521018f47b251b4105a8fccee2b9b741491b50c65997b509781237beb3'
 assert c['templates'][:98]==parent['templates'] and c['terms'][:len(parent['terms'])]==parent['terms']
 done,sizes,depths,counts=env['ns']['replay'](c)
 assert len(done)==99 and c['roots']==parent['roots']+['asDomainIrreflexivity']
 s=done['asDomainIrreflexivity'];pool={tuple(t):i for i,t in enumerate(c['terms'])}
 b=lambda k,a,z:pool[(k,a,z)]
 a,x,u=s['parameters'];z=pool[('NUM',0)];f=pool[('NUM',1)]
 domain=b('Q',u,b('I',b('R',a,u),b('R',x,u)))
 irr=b('I',b('R',x,x),f)
 assert s['output']==b('Q',x,b('I',domain,irr))
 assert s['guards']==[] and s['disequalities']==[[x,z],[a,x],[a,u],[x,u]]
 assert len(s['proof'])==4 and [r['rule'] for r in s['proof']]==['CALL','CALL','MP','GEN']
 assert s['proof'][0]['args']==['k',[irr,domain],[]]
 assert s['proof'][1]['args']==['nativeIrreflexivityPositiveLabel',[x],[]]
 assert s['proof'][2]['args']==[0,1] and s['proof'][3]['args']==[x,2] and s['endpoint']==3
 assert sizes['asDomainIrreflexivity']==2242351 and depths['asDomainIrreflexivity']==73
 return sizes,depths
sizes,depths=check(C);neg=[]
for mode in ['missing_nonzero','wrong_generalization','reversed_MP','wrong_domain','bad_prior_reference','changed_parent']:
 c=copy.deepcopy(C);s=c['templates'][-1]
 if mode=='missing_nonzero':s['disequalities']=s['disequalities'][1:]
 elif mode=='wrong_generalization':s['proof'][-1]['args'][0]=s['parameters'][2]
 elif mode=='reversed_MP':s['proof'][2]['args'].reverse()
 elif mode=='wrong_domain':s['output']=s['parameters'][0]
 elif mode=='bad_prior_reference':s['proof'][3]['args'][1]=3
 else:c['templates'][0]['output']=c['templates'][0]['parameters'][0]
 try:check(c)
 except (AssertionError,KeyError,ValueError,IndexError):neg.append(mode)
 else:raise AssertionError(('invalid AS IRR accepted',mode))
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_RESTRICTED_AS_IRR_PASS','certificate_sha256':pin,'parent_sha256':C['parent_certificate_sha256'],'templates':99,'new_rows':4,'closed_GEN':True,'negative_controls':neg,'tree_nodes_after_erasure':sizes['asDomainIrreflexivity'],'scope':'Exact restricted AS IRR follows from accepted native IRR by K, MP and closed GEN. No empty/adjunction/arithmetic graph supplier or kernel theorem.'}
out=H/'native-as-irr-independent-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
