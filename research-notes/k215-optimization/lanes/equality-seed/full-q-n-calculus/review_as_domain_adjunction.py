"""Independent bounded review of fixed-domain AS adjunction130."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;p=H/'review_native_r00_erasure.py';body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),e);M=e['M']
pins={'native-as-domain-adjunction-proof.txt':'9c5797135721fc1e2ae1d215f50083b9e505413f6a449fe761ba6e2b31827297','native-as-domain-adjunction-certificate.json':'4fb0f734f5223c29ac805526c7db62c170096b87ef70d753c4bc8571d52fd66c','native-q218-adjunction-exists-certificate.json':'b027bd980db2bb635dcaa65a7b8fc22382a53ca8d8953bad97839ba99a95c7dd','build-native-as-domain-adjunction-v2.py':'81858311c5df07cad17daa7457046855657e325b6e2f44796af93bb95e490ba2'}
for f,h in pins.items():assert hashlib.sha256((M/f).read_bytes()).hexdigest()==h
C=json.loads((M/'native-as-domain-adjunction-certificate.json').read_text());B=json.loads((M/'native-q218-adjunction-exists-certificate.json').read_text())
names=['asDomainAdjunctionWitnessRestriction','asDomainAdjunctionInstance','asDomainAdjunctionAxiom']
def check(c):
 assert c['source_pin']==B['source_pin'] and c['parent_certificate_sha256']==pins['native-q218-adjunction-exists-certificate.json']
 assert c['terms'][:len(B['terms'])]==B['terms'] and c['templates'][:127]==B['templates'] and len(c['templates'])==130
 assert c['roots']==names and c['format']=='native-as-domain-adjunction-v1'
 done,sizes,depths,counts=e['ns']['replay'](c)
 pool={tuple(t):i for i,t in enumerate(c['terms'])};f=pool[('NUM',1)];zero=pool[('NUM',0)]
 I=lambda a,b:pool[('I',a,b)];Q=lambda a,b:pool[('Q',a,b)];R=lambda a,b:pool[('R',a,b)];E=lambda a,b:pool[('E',a,b)]
 N=lambda a:I(a,f);And=lambda a,b:N(I(a,N(b)));iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:N(Q(x,N(a)))
 Nb=lambda a,b,v:And(Q(v,iff(R(a,v),R(b,v))),Q(v,iff(R(v,a),R(v,b))))
 parameters=done[names[0]]['parameters'];d,a,b,w,v=parameters;cc=E(a,a);u=R(cc,b);z=E(cc,b);s=R(a,a)
 Dom=lambda y:Q(w,I(R(d,w),R(y,w)))
 n=Nb(u,b,v);r=R(z,u);Ad=And(I(I(N(R(a,u)),n),r),I(r,I(N(R(a,u)),n)))
 AQ=Q(u,Ad);P=And(Dom(z),Q(u,I(Dom(u),Ad)));Da=Dom(a);Db=Dom(b)
 outputs=[I(Da,I(AQ,P)),I(Da,I(Db,Ex(z,P))),Q(a,I(Da,Q(b,I(Db,Ex(z,P)))))]
 point=[(d,w),(d,u),(a,w),(a,u),(w,u),(w,z),(u,z)]
 parent=[(zero,a),(a,cc),(a,s),(a,u),(a,z),(b,v),(b,cc),(b,u),(v,cc),(v,u),(v,z),(cc,s),(cc,u),(cc,z),(s,u),(s,z),(u,z)]
 norm=lambda ps:{frozenset(p) for p in ps}
 instance=norm(point+parent+[(z,d),(z,w),(z,a)])
 final=instance|norm([(b,d),(b,w),(b,a),(d,a),(d,b),(d,w),(w,a),(w,b),(a,b),(v,d),(v,w)])
 ne=[norm(point),instance,final];assert [len(x) for x in ne]==[7,23,29]
 for j,name in enumerate(names):
  t=done[name];assert t['parameters']==parameters and t['guards']==[] and norm(t['disequalities'])==ne[j] and len(t['disequalities'])==len(ne[j])
  assert t['output']==outputs[j] and len(t['proof'])==[101,131,147][j]
  assert sizes[name]==[53183226,511837385,520902058][j]
  assert all(r['rule'] in ['CALL','MP','GEN'] for r in t['proof'])
 # Evaluate ONLY labels occurring in guards, not formulas.
 val={d:1,a:3,b:4,w:2,v:21444};cache={}
 def label(t):
  if t in val:return val[t]
  if t in cache:return cache[t]
  k=c['terms'][t]
  if k[0]=='NUM':return k[1]
  assert k[0] in ['I','Q','R','E'];x,y=label(k[1]),label(k[2]);assert x.bit_length()<=32 and y.bit_length()<=32
  if k[0]=='Q':x,y=y,x
  z=2*(x+y)*(x+y+1)+4*y+{'I':0,'Q':2,'R':1,'E':3}[k[0]];cache[t]=z;return z
 assert (label(cc),label(s),label(u),label(z))==(99,97,21441,21443)
 values=[(label(x),label(y)) for x,y in done[names[-1]]['disequalities']];assert all(x!=y for x,y in values)
 return done,sizes,depths,counts,values
D,S,DP,CT,values=check(C);negative=[]
for mode in ['missing_alignment_guards','missing_original_domain','reversed_alignment','changed_fixed_binder','wrong_final_binder','omitted_domain_membership','wrong_witness_call','open_HYP','forward_MP','changed_parent']:
 c=copy.deepcopy(C);s=c['templates'][-3];ts=c['terms'];pool={tuple(t):i for i,t in enumerate(ts)}
 def t(k,a,b):
  key=(k,a,b)
  if key not in pool:pool[key]=len(ts);ts.append(list(key))
  return pool[key]
 if mode=='missing_alignment_guards':s['disequalities']=[]
 elif mode=='missing_original_domain':s=c['templates'][-2];s['output']=ts[s['output']][2]
 elif mode=='reversed_alignment':
  row=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='domainBinderAlignment');row['args'][1][-2:]=row['args'][1][-2:][::-1]
 elif mode=='changed_fixed_binder':
  # Alter the first domain premise's Q binder only.
  out=s['output'];da=ts[out][1];s['output']=t('I',t('Q',s['parameters'][0],ts[da][2]),ts[out][2])
 elif mode=='wrong_final_binder':s=c['templates'][-1];s['proof'][-1]['args'][0]=s['parameters'][0]
 elif mode=='omitted_domain_membership':
  s=c['templates'][-3];out=s['output'];rest=ts[out][2];pair=ts[rest][2];inside=ts[pair][1];negq=ts[inside][2];q=ts[negq][1];s['output']=t('I',ts[out][1],t('I',ts[rest][1],q))
 elif mode=='wrong_witness_call':
  s=c['templates'][-2];row=next(r for r in s['proof'] if r['rule']=='CALL' and r['args'][0]=='nativeNeighborhoodAdjunctionExists');row['args'][1][0],row['args'][1][1]=row['args'][1][1],row['args'][1][0]
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 elif mode=='forward_MP':
  j,row=next((j,r) for j,r in enumerate(s['proof']) if r['rule']=='MP');row['args'][0]=j
 else:c['templates'][0]['output']=c['templates'][0]['parameters'][0]
 try:check(c)
 except (AssertionError,KeyError,ValueError,IndexError):negative.append(mode)
 else:raise AssertionError(('invalid restricted adjunction accepted',mode))
# Remeasure numerical constructor depth independently of proof-tree depth.
f=next(n for n in ast.parse((H/'review_q218_native_library.py').read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='depth_profile');ns={}
exec(ast.unparse(f).replace("elif op != 'MP':", "elif op not in ('MP', 'CODE_ALIAS_R00'):"),ns)
nd=ns['depth_profile'](C);assert nd==62
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FIXED_DOMAIN_AS_ADJUNCTION_PASS','pins':pins,'templates':130,'parent_prefix':127,'new_roots':{n:{'tree_nodes':S[n],'proof_depth':DP[n]} for n in names},'guard_counts':[7,23,29],'example_guard_values':values,'negative_controls':negative,'maximum_tree_nodes':max(S.values()),'numeric_constructor_depth':nd,'max_arity':max(len(s['parameters']) for s in C['templates']),'max_compact_rows':max(len(s['proof']) for s in C['templates']),'scope':'Exact native AS-domain adjunction at stated label guards; complete finite replay. No arithmetic graph or full-Q/kernel/literal-machine completion.'}
out=H/'as-domain-adjunction-independent-check.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
