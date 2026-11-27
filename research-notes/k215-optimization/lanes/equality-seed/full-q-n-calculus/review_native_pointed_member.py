"""Independent finite raw CADJ pointed-member replay."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;p=H/'review_native_r00_erasure.py';body=[]
for s in ast.parse(p.read_text()).body:
 if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Tuple):break
 body.append(s)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);M=env['M'];B=env['B']
pins={'native-raw-cadj-pointed-member-proof.txt':'b80b1746e935bb23eb5a9ab13d9a3d4975145b521621ef00d705d2551fe61928','native-raw-cadj-pointed-member-certificate.json':'4882327099cc134fd6ac667022280f7129c94f249ec5364fc161fb9dd9f296c9','build-native-raw-cadj-pointed-member.py':'9979946343eaf5488f00be8883805219750676fad577eaec02eda6534d032d62'}
for f,h in pins.items():assert hashlib.sha256((M/f).read_bytes()).hexdigest()==h
C=json.loads((M/'native-raw-cadj-pointed-member-certificate.json').read_text())
def check(c):
 assert c['source_pin']==B['source_pin'] and c['parent_certificate_sha256']=='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
 assert c['templates'][:95]==B['templates'] and c['terms'][:len(B['terms'])]==B['terms'] and len(c['templates'])==96
 assert c['roots']==['rawCadjPointedMember'] and c['format']=='native-raw-cadj-pointed-member-v1'
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 done,sizes,depths,counts=env['ns']['replay'](c)
 s=done['rawCadjPointedMember'];a,b,z,u=s['parameters'];pool={tuple(t):i for i,t in enumerate(c['terms'])};f=pool[('NUM',1)]
 I=lambda a,b:pool[('I',a,b)];R=lambda a,b:pool[('R',a,b)];E=lambda a,b:pool[('E',a,b)];Q=lambda a,b:pool[('Q',a,b)]
 n=lambda a:I(a,f);conj=lambda a,b:n(I(a,n(b)))
 p=R(a,u);e=E(u,b);r=R(z,u);q=I(p,e);matrix=conj(I(q,r),I(r,q))
 assert s['output']==I(Q(u,matrix),R(z,b))
 assert s['guards']==[] and s['disequalities']==[[u,z],[u,b]] and len(s['proof'])==232
 assert sizes[s['name']]==7551352 and depths[s['name']]==83
 return sizes,depths,counts
sizes,depths,counts=check(C);negative=[]
for mode in ['missing_u_z','missing_u_b','wrong_H4','wrong_H5','wrong_SYM','wrong_output','wrong_GEN','open_HYP','forward_MP','new_alias']:
 c=copy.deepcopy(C);s=c['templates'][-1]
 if mode=='missing_u_z':s['disequalities']=s['disequalities'][1:]
 elif mode=='missing_u_b':s['disequalities']=s['disequalities'][:1]
 elif mode in ['wrong_H4','wrong_H5','wrong_SYM']:
  kind=mode[6:];r=next(r for r in s['proof'] if r['rule']==kind);r['args'][0],r['args'][1]=r['args'][1],r['args'][0]
 elif mode=='wrong_output':s['output']=s['parameters'][0]
 elif mode=='wrong_GEN':next(r for r in s['proof'] if r['rule']=='GEN')['args'][0]=s['parameters'][1]
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='new_alias':s['proof'][0]['rule']='CODE_ALIAS_R00';s['proof'][0]['args']=[0]
 else:
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('bad pointed-member accepted',mode))
# Source label arithmetic is bounded diagnostic only; the polynomial inequality is direct.
for a in range(9):
 for b in range(9):
  i=2*(a+b)*(a+b+1)+4*b;u=i+1;z=i+3
  assert z==u+2 and u>=4*b+1>b
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NATIVE_POINTED_MEMBER_PASS','pins':pins,'templates':96,'new_rows':232,'primitive_tree_nodes':sizes['rawCadjPointedMember'],'proof_tree_depth':depths['rawCadjPointedMember'],'negative_controls':negative,'source_label_samples':81,'scope':'Exact conditional raw CADJ matrix supplier, no added aliases, no raw-E specialization or full adjunction claim.'}
out=H/'native-pointed-member-independent-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
