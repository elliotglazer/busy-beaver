"""Independent exact X0-composition definition and numeric-validation review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,importlib.util,json,math
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
cp=K/'x0-composition-definition-block-v1.json';CP='12c14fdd2c10d68036369503f3fd662afbdd5b6053e33d1e31a9ec94ba70fb76';assert hashlib.sha256(cp.read_bytes()).hexdigest()==CP;C=json.loads(cp.read_text())
refs={'P':(H/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'),'U':(W/'review/q218-u-integration/native-empty-p-u-domain-certificate.json','0c49267cd2c5deaf6035cbbe401f41c68029a63381106523a6d110e41f532694'),'class':(H/'native-empty-p-class-certificate.json','6c1561456c4bd64ab8d893c77307e42fe9e72256d8d0d0efe3124f3daed3fb2a'),'fun':(E/'native-empty-bijection-certificate.json','1e6569cbc2f0de5d053c8e38c482e37e9f1c42b85e7f86184ec407bf14c048cc')}
data={}
for k,(p,h) in refs.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h;data[k]=json.loads(p.read_text())
prior=H/'check-pu-definition-block-independent.py';assert hashlib.sha256(prior.read_bytes()).hexdigest()=='135008abe1d0efd42ece93be9d30e297e1e641c0a437c725f0219b5ef3cd8b0c'
pool={};terms=[];state_count=0;names={'intern','I','N','And','RR','QQ','V','B','reader','dom','relabel_free'}
exec(compile(ast.Module(body=[n for n in ast.parse(prior.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(prior)+'-independent-reader','exec'))
F=intern(('F',));can={k:reader(c['terms'])[0] for k,c in data.items()}
P=can['P'](data['P']['definitions']['P_row3']);U=can['U'](data['U']['definitions']['U_row3']);Class=can['class'](data['class']['definitions']['Class_row3']);Well=can['P'](data['P']['definitions']['Well_rc']);App=can['P'](data['P']['definitions']['App_ruv']);Fun=can['fun'](data['fun']['definitions']['Fun_fXY'])
def rename(a,**pairs):return relabel_free(a,tuple(sorted((int(x),y) for x,y in pairs.items())))
def relabel(a,pairs):return relabel_free(a,tuple(sorted(pairs.items())))
def app(r,x,y):return relabel(App,{3:r,6:x,7:y})
def well(r,s):return relabel(Well,{3:r,4:s})
def fun(f,x,y):return relabel(Fun,{3:f,11:x,12:y})
@lru_cache(None)
def bind(a,label,depth=0):
 t=terms[a]
 if t[0]=='V':return B(depth) if t[1]==label else a
 if t[0] in ('F','B'):return a
 if t[0]=='Q':return QQ(bind(t[1],label,depth+1))
 return intern((t[0],*(bind(z,label,depth) for z in t[1:])))
def all_raw(x,A):return QQ(bind(A,x))
def all_d(x,A):return all_raw(x,I(dom(x),A))
def ex_d(x,A):return N(all_raw(x,N(And(dom(x),A))))
def compose(g,f,h):
 x,z,y=500,501,502
 return all_d(x,all_d(z,And(I(app(h,x,z),ex_d(y,And(app(f,x,y),app(g,y,z)))),I(ex_d(y,And(app(f,x,y),app(g,y,z))),app(h,x,z)))))
def check(c):
 ts=c['terms']
 for j,t in enumerate(ts):
  assert t[0] in ('NUM','I','Q','R')
  if t[0]=='NUM':assert type(t[1])is int and t[1]>0
  else:assert len(t)==3 and all(type(a)is int and 0<=a<j for a in t[1:])
 ca,fv=reader(ts);ff=next(j for j,t in enumerate(ts) if t==['NUM',1])
 def imp(t):assert ts[t][0]=='I';return ts[t][1],ts[t][2]
 def neg(t):a,b=imp(t);assert b==ff;return a
 def con(t):a,nb=imp(neg(t));return a,neg(nb)
 def allD(t):
  assert ts[t][0]=='Q';ll=ts[ts[t][1]];assert ll[0]=='NUM';x=ll[1];d,t=imp(ts[t][2]);assert ca(d)==dom(x);return x,t
 def exD(t):
  z=neg(t);assert ts[z][0]=='Q';x=ts[ts[z][1]][1];d,t=con(neg(ts[z][2]));assert ca(d)==dom(x);return x,t
 guards=[]
 def allU(t,cl=False):
  r,t=allD(t);s,t=allD(t)
  for kind,a in [('Well',well(r,s)),('P',relabel(P,{3:r})),('U',relabel(U,{3:r}))]+([('Cl',relabel(Class,{3:r}))] if cl else []):
   guard,t=imp(t);assert ca(guard)==a,(kind,r,s);guards.append((kind,r,s))
  return (r,s),t
 def exU(t):
  r,t=exD(t);s,t=exD(t)
  for kind,a in [('Well',well(r,s)),('P',relabel(P,{3:r})),('U',relabel(U,{3:r}))]:
   guard,t=con(t);assert ca(guard)==a,(kind,r,s);guards.append((kind,r,s))
  return (r,s),t
 X=(17,18);Y,t=allU(c['roots']['X0Composition_X17'],True);Z,t=allU(t,True);f,t=allU(t);g,t=allU(t)
 premise,t=imp(t);f1,f2=con(premise);assert ca(f1)==fun(f[0],X[0],Y[0]);assert ca(f2)==fun(g[0],Y[0],Z[0])
 h,t=exU(t);hfun,hcomp=con(t);assert ca(hfun)==fun(h[0],X[0],Z[0]);assert ca(hcomp)==compose(g[0],f[0],h[0])
 assert ca(c['roots']['Compose_g11_f3_h15'])==compose(11,3,15)
 assert fv(c['roots']['X0Composition_X17'])=={1,17} and fv(c['roots']['Compose_g11_f3_h15'])=={1,3,11,15}
 roles=(*Y,*Z,*f,*g,*h);assert len(set(roles))==10 and min(roles)>18 and max(roles)<4096
 return {'Y':Y,'Z':Z,'f':f,'g':g,'h':h,'guards':guards}
roles=check(C)
# Test the exact versioned validation layer and unchanged saved natural nodes.
vp=K/'validated_pu_expander_v1.py';VP='deb3625cccbf682e29fadac1601ed9be4d0fed5377975e68426a135139f7ae04';assert hashlib.sha256(vp.read_bytes()).hexdigest()==VP
spec=importlib.util.spec_from_file_location('review_validated_pu',vp);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
e=m.ValidatedPUExpander([1,3,4,11,12],probe=4096,seconds=5);root={'P0_bound11':e.P0((11,12)),'P_row3':e.P((3,4)),'PDomain_row3support4':e.PDomain((3,4)),'U_row3':e.U((3,4)),'UDomain_row3support4':e.UDomain((3,4))};clauses=[e.P0Clause((11,12),j) for j in range(11)]
old=json.loads((K/'pu-definition-block-v1.json').read_text());assert e.terms==old['terms'] and root==old['roots'] and clauses==old['gamma_clauses_bound11']
invalid=[]
cases=[('probe_float',{'probe':4096.5}),('probe_bool',{'probe':True}),('probe_zero',{'probe':0}),('domain_float',{'domain_parameter':1.0}),('node_bool',{'node_cap':True}),('node_float',{'node_cap':20000.0}),('depth_zero',{'depth_cap':0}),('seconds_bool',{'seconds':True}),('seconds_nan',{'seconds':math.nan}),('seconds_inf',{'seconds':math.inf}),('seconds_negative',{'seconds':-1})]
for n,args in cases:
 try:m.ValidatedPUExpander([1,3,4],**args)
 except ValueError:invalid.append(n)
 else:raise AssertionError(n)
for val in (True,1.0,0,-1,'3'):
 try:m.ValidatedPUExpander([1,3,val])
 except ValueError:invalid.append('free_'+repr(val))
 else:raise AssertionError(val)
for val in (3.0,True,'3',0,-1):
 try:e.D(val)
 except ValueError:invalid.append('label_'+repr(val))
 else:raise AssertionError(val)
negative=[]
# Modify the first two universal guards and actual relation roles in valid DAGs.
for mode in ('drop_P','drop_U','drop_Class','swap_function_rows','change_domain_parameter'):
 bad=copy.deepcopy(C);ts=bad['terms'];rr=bad['roots']['X0Composition_X17']
 if mode in ('drop_P','drop_U','drop_Class'):
  t=ts[ts[rr][2]][2];t=ts[ts[t][2]][2] # after D19 and D20
  wellnode=t;pnode=ts[wellnode][2];unode=ts[pnode][2];clnode=ts[unode][2]
  a,b={'drop_P':(wellnode,pnode),'drop_U':(pnode,unode),'drop_Class':(unode,clnode)}[mode];ts[a][2]=ts[b][2]
 elif mode=='swap_function_rows':
  j=next(j for j,t in enumerate(ts) if t==['NUM',25]);t=next(t for t in reversed(ts) if t[0]=='R' and ts[t[1]]==['NUM',23]);t[1]=j
 else:
  j=next(j for j,t in enumerate(ts) if t==['NUM',17]);t=next(t for t in ts if t[0]=='R' and ts[t[1]]==['NUM',1]);t[1]=j
 try:check(bad)
 except (AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_X0_COMPOSITION_DEFINITION_AND_VALIDATION_PASS','artifact_sha256':CP,'validated_wrapper_sha256':VP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'nodes':len(C['terms']),'roles':roles,'saved_PU_nodes_unchanged':len(e.terms),'invalid_inputs_rejected':invalid,'source_mutations_rejected':negative,'canonical_nodes':len(terms),'scope':'Only exact composition-clause expansion and validated input boundary. No X0, D, J, E0 or composition-existence proof.'}
out=H/'x0-composition-definition-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
