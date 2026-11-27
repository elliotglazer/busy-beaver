"""Independent compact matching-binder adjunction replay."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;p=H/'review_native_r00_erasure.py';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),e);M=e['M'];B=e['B']
pins={'native-matching-binder-adjunction-proof.txt':'9422e569746cc3a6e63a9bd64a0f90016bda0241982f44f93d0f8d1e1a114eaf','native-matching-binder-adjunction-certificate.json':'ce9ea11ccb803880887645f563a9e8b606c23d4f048c5db7389cc11a13229a9a','build-native-matching-binder-adjunction.py':'be60b95e2e0be70e482fed8e2db42fdbda9fe9351055ebc634a00650c2fddaf8'}
for f,v in pins.items():assert hashlib.sha256((M/f).read_bytes()).hexdigest()==v
C=json.loads((M/'native-matching-binder-adjunction-certificate.json').read_text())
names=['complementCadjBooleanComposition','matchingBinderAdjunction','adjunctionIncludesOriginalRow','matchingBinderAdjunctionDomainClosure']
def check(c):
 assert c['source_pin']==B['source_pin'] and c['parent_certificate_sha256']=='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
 assert c['terms'][:len(B['terms'])]==B['terms'] and c['templates'][:95]==B['templates'] and len(c['templates'])==99
 assert c['roots']==names and c['format']=='native-matching-binder-adjunction-v1'
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 done,sizes,depths,counts=e['ns']['replay'](c)
 pool={tuple(t):i for i,t in enumerate(c['terms'])};f=pool[('NUM',1)]
 I=lambda a,b:pool[('I',a,b)];Q=lambda a,b:pool[('Q',a,b)];R=lambda a,b:pool[('R',a,b)]
 N=lambda a:I(a,f);And=lambda a,b:N(I(a,N(b)));iff=lambda a,b:And(I(a,b),I(b,a))
 Nb=lambda a,b,v:And(Q(v,iff(R(a,v),R(b,v))),Q(v,iff(R(v,a),R(v,b))))
 comp=lambda p,t:And(I(N(p),t),I(t,N(p)))
 cadj=lambda t,r,n:And(I(I(t,n),r),I(r,I(t,n)))
 adj=lambda p,r,n:cadj(N(p),r,n)
 for j,name in enumerate(names):
  s=done[name];assert s['guards']==[] and s.get('disequalities',[])==[]
  if j==0:
   p,t,r,n=s['parameters'];expected=I(comp(p,t),I(cadj(t,r,n),adj(p,r,n)))
  elif j==1:
   a,b,t,z,u,v=s['parameters'];p=R(a,u);r=R(z,u);n=Nb(u,b,v)
   expected=I(Q(u,comp(p,R(t,u))),I(Q(u,cadj(R(t,u),r,n)),Q(u,adj(p,r,n))))
  elif j==2:
   p,r,n=s['parameters'];expected=I(adj(p,r,n),I(p,r))
  else:
   d,x,b,z,u,v=s['parameters'];p=R(x,u);r=R(z,u);n=Nb(u,b,v);base=R(d,u)
   expected=I(Q(u,adj(p,r,n)),I(Q(u,I(base,p)),Q(u,I(base,r))))
  assert s['output']==expected
  assert len(s['proof'])==[561,38,162,55][j] and sizes[name]==[5143461,5405034,1394917,1796223][j]
 return sizes,depths,counts
sizes,depths,counts=check(C);negative=[]
for mode in ['drop_comp','drop_domain','wrong_GEN','reverse_inclusion','open_HYP','forward_MP','binder_changed','new_alias']:
 c=copy.deepcopy(C);s=c['templates'][-1];ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)}
 def t(k,a,b):
  key=(k,a,b)
  if key not in pool:pool[key]=len(ts);ts.append(list(key))
  return pool[key]
 if mode=='drop_comp':s=c['templates'][-3];s['output']=ts[s['output']][2]
 elif mode=='drop_domain':
  a,z=ts[s['output']][1:];s['output']=t('I',a,ts[z][2])
 elif mode=='wrong_GEN':next(r for r in s['proof'] if r['rule']=='GEN')['args'][0]=s['parameters'][0]
 elif mode=='reverse_inclusion':
  s=c['templates'][-2];ad=ts[s['output']][1];p,r,n=s['parameters'];s['output']=t('I',ad,t('I',r,p))
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='forward_MP':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 elif mode=='binder_changed':
  s=c['templates'][-3];a,b,cc,z,u,v=s['parameters'];out=s['output'];compq=ts[out][1];s['output']=t('I',t('Q',a,ts[compq][2]),ts[out][2])
 else:s['proof'][0]['rule']='CODE_ALIAS_R00';s['proof'][0]['args']=[0]
 try:check(c)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('invalid matching-binder proof accepted',mode))
for a in range(10):
 for b in range(10):
  s=8*a*a+8*a+1;cc=s+2;u=2*(cc+b)*(cc+b+1)+4*b+1
  assert a<s<cc<u
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_MATCHING_BINDER_ADJUNCTION_PASS','pins':pins,'templates':99,'roots':{n:{'tree_nodes':sizes[n],'proof_depth':depths[n]} for n in names},'negative_controls':negative,'actual_binder_inequality_samples':100,'scope':'Exact common-binder composition and domain closure only. Actual complement binder s and CADJ binder u are provably distinct; a separate native alpha certificate is required.'}
out=H/'matching-binder-adjunction-independent-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
