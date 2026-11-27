"""Independent compact replay of concrete self-test UI and full AS empty."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import ast,copy,json,hashlib
H=Path(__file__).resolve().parent;p=H/'review_native_r00_erasure.py';body=[]
for s in ast.parse(p.read_text()).body:
 if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Tuple):break
 body.append(s)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);M=env['M']
pins={'native-as-domain-empty-proof.txt':'f008baedaa0eddc265cfe49607a4b44481986a7fbc888397a3662f33f4f99f52',
'native-as-domain-irreflexivity-certificate.json':'cde5a8d709a520ddc1ee6794328197f55c19a9a2155a2187766db241edafcbaf',
'native-as-empty-witness-matrix-certificate.json':'730f42fb7fa8647c5f449329f744f6511503cc70a3dc24349b977012ee7ef041',
'native-as-domain-empty-certificate.json':'32de16c03f1fd67c9542166c1edefae5bea3f47b51a65f6dbfd33751b2505612',
'build-native-as-empty-witness-matrix.py':'efa2a1d1b7fdaa5cd94dc6b8af640010aa495e715cd7bd58f5cc885828429fff',
'build-native-as-domain-empty.py':'2e1e6be6d0a03f141d90ac012c775c0a8c332abad8c1633ebace70d633738ca7'}
for file,pin in pins.items():assert hashlib.sha256((M/file).read_bytes()).hexdigest()==pin
B=json.loads((M/'native-as-domain-irreflexivity-certificate.json').read_text());U=json.loads((M/'native-as-empty-witness-matrix-certificate.json').read_text());C=json.loads((M/'native-as-domain-empty-certificate.json').read_text())
ui_names=['asDomainSelfTestInstance','asEmptyAtParameterMatrix','asEmptyParameterInDomain']
empty_names=['asEmptyEqualityWitnessDomain','asEmptyEqualityWitnessMatrix','asDomainEmptyAxiom']
def checks(c,parent,ui):
 assert c['source_pin']==parent['source_pin']
 assert c['parent_certificate_sha256']==pins['native-as-domain-irreflexivity-certificate.json' if ui else 'native-as-empty-witness-matrix-certificate.json']
 assert c['format']==('native-as-empty-witness-matrix-v1' if ui else 'native-as-domain-empty-axiom-v1')
 assert c['terms'][:len(parent['terms'])]==parent['terms'] and c['templates'][:len(parent['templates'])]==parent['templates']
 assert len(c['templates'])==len(parent['templates'])+3
 done,sizes,depths,counts=env['ns']['replay'](c)
 assert c['roots']==(ui_names if ui else empty_names)
 pool={tuple(t):i for i,t in enumerate(c['terms'])};f=pool[('NUM',1)];zero=pool[('NUM',0)]
 I=lambda a,b:pool[('I',a,b)];Q=lambda a,b:pool[('Q',a,b)];R=lambda a,b:pool[('R',a,b)];E=lambda a,b:pool[('E',a,b)]
 N=lambda a:I(a,f);A=lambda a,b:N(I(a,N(b)));Ex=lambda x,a:N(Q(x,N(a)))
 for ix,name in enumerate(c['roots']):
  s=done[name];pars=s['parameters'];assert s['guards']==[]
  if ui:
   if ix<2:
    a,x,u=pars;d=Q(u,I(R(a,u),R(x,u)));target=I(R(a,x),R(x,x))
    expected=I(d,target) if ix==0 else Q(x,I(d,N(R(a,x))))
    ne=[[a,x],[a,u],[x,u]]+([] if ix==0 else [[x,zero]])
   else:
    a,u=pars;expected=Q(u,I(R(a,u),R(a,u)));ne=[]
  else:
   if ix==0:
    a,z,u=pars;expected=I(E(a,z),Q(u,I(R(a,u),R(z,u))));ne=[[a,z],[a,u],[z,u]]
   else:
    a,z,x,u=pars;dz=Q(u,I(R(a,u),R(z,u)));dx=Q(u,I(R(a,u),R(x,u)));ez=Q(x,I(dx,N(R(z,x))))
    expected=I(E(a,z),ez) if ix==1 else Ex(z,A(dz,ez))
    ne=[[pars[i],pars[j]] for i in range(4) for j in range(i+1,4)]+[[x,zero]]
  assert s['output']==expected and s['disequalities']==ne
  assert len(s['proof'])==([18,57,4] if ui else [10,86,195])[ix]
  assert all(r['rule'] in ['CALL','R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218','MP','GEN'] for r in s['proof'])
 assert counts['CODE_ALIAS_R00']==3
 if not ui:assert sizes['asDomainEmptyAxiom']==22834867 and depths['asDomainEmptyAxiom']==123
 return done,sizes,depths,counts
UD,US,UP,UC=checks(U,B,True);CD,CS,CP,CC=checks(C,U,False)
negative=[]
for mode in ['ui_missing_freshness','ui_wrong_transport_call','ui_wrong_Gen','ui_wrong_target','matrix_missing_nonzero','empty_missing_x_z','empty_missing_a_u','empty_missing_nonzero','empty_wrong_H5','empty_wrong_H3','empty_wrong_Gen','empty_omitted_domain','empty_open_HYP','empty_forward_MP','empty_extra_alias']:
 ui=mode.startswith('ui_') or mode.startswith('matrix_');c=copy.deepcopy(U if ui else C);s=c['templates'][-3 if mode.startswith('ui_') else -2 if mode.startswith('matrix_') else -1]
 if mode in ('ui_missing_freshness','matrix_missing_nonzero','empty_missing_x_z','empty_missing_a_u','empty_missing_nonzero'):
  if mode=='ui_missing_freshness':s['disequalities']=[]
  elif mode in ('matrix_missing_nonzero','empty_missing_nonzero'):s['disequalities']=s['disequalities'][:-1]
  else:
   a,z,x,u=s['parameters'];bad=[z,x] if mode=='empty_missing_x_z' else [a,u];s['disequalities']=[p for p in s['disequalities'] if p!=bad]
 elif mode=='ui_wrong_transport_call':
  r=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='rAtomSecondReverse');r['args'][0]='rAtomSecondForward'
 elif mode.endswith('wrong_Gen'):
  r=next(r for r in reversed(s['proof']) if r['rule']=='GEN');r['args'][0]=s['parameters'][0]
 elif mode=='ui_wrong_target':s['output']=s['parameters'][0]
 elif mode=='empty_wrong_H5':next(r for r in s['proof'] if r['rule']=='H5')['args'].reverse()
 elif mode=='empty_wrong_H3':
  r=next(r for r in s['proof'] if r['rule']=='H3');r['args'][1],r['args'][2]=r['args'][2],r['args'][1]
 elif mode=='empty_omitted_domain':
  ts=c['terms'];out=s['output'];q=ts[out][1];np=ts[q][2];conj=ts[np][1];inside=ts[conj][1];negempty=ts[inside][2]
  pool={tuple(t):i for i,t in enumerate(ts)}
  def term(t):
   k=tuple(t)
   if k not in pool:pool[k]=len(ts);ts.append(t)
   return pool[k]
  newq=term(['Q',s['parameters'][1],negempty]);s['output']=term(['I',newq,pool[('NUM',1)]])
 elif mode=='empty_open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='empty_forward_MP':
  j,r=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');r['args'][0]=j
 else:s['proof'][0]['rule']='CODE_ALIAS_R00';s['proof'][0]['args']=[0]
 try:checks(c,B if ui else U,ui)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('invalid empty proof accepted',mode))
newrows=[r for c in [U,C] for s in c['templates'][-3:] for r in s['proof']]
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NATIVE_AS_EMPTY_PASS','pins':pins,'templates_replayed':105,'new_templates':6,'new_rule_counts':dict(Counter(r['rule'] for r in newrows)),'old_alias_rows_retained':3,'new_alias_rows':0,'roots':{n:{'tree_nodes':(US if n in US else CS)[n],'depth':(UP if n in UP else CP)[n]} for n in ui_names+empty_names},'negative_controls':negative,'scope':'Exact finite concrete UI and existential AS empty supplier on D_a, under stated native label guards and previously reviewed R00 erasure. No general UI oracle, emitted numeric packet, adjunction, arithmetic graph or kernel theorem.'}
out=H/'native-as-empty-independent-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
