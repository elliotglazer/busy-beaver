"""Independent canonical C1 Range to exact old composition input review."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
CP='81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c1-canonical-range-input-certificate.json',CP);S=load(K/'x0-full-definition-block-v1.json',SP);O=load(K/'native-c1-whole-witness-coordinate-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP)
assert len(C['templates'])==98 and C['templates'][:97]==P['templates']and C['terms'][:len(P['terms'])]==P['terms']and C['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));R=lambda x,y:mk('R',num(x),num(y))
cm=canon(C['terms']);sm=canon(S['terms']);om=canon(O['terms'])
# Canonical Fun is reached through two current-U class and two relation binders.
j=sm[S['roots']['X0Composition_X17']];typing=[]
for row,sup,isclass in[(19,20,True),(21,22,True),(23,24,False),(25,26,False)]:
 dr,j=allguard(j,row);ds,j=allguard(j,sup);fields=[]
 for _ in range(4 if isclass else 3):f,j=imp(j);fields.append(f)
 assert fv(dr)=={1,row}and fv(ds)=={1,sup};assert fv(fields[0])=={1,row,sup}
 typing.append([row,sup,len(fields)])
main,output=imp(j);cf,cg=conj(main);assert cf==sm[8258]and cg==sm[8317]and output==sm[9426]
nr,nt=conj(cf);assert(nr,nt)==(sm[8142],sm[8255])
# Old Fun is obtained from the ACTUAL old witness premise, not its definition key.
os=next(s for s in O['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed');premise,oldout=imp(om[os['output']]);oldempty,of=conj(premise);orr,ot=conj(of)
assert oldempty==om[33242]and of==om[34019]and(orr,ot)==(om[33260],om[34016])
assert of==om[O['definitions']['Fun_f31_X11_Y34']]
_,supportex=conj(exists(oldout,27));exists(supportex,28)
assert fv(nr)==fv(orr)=={1,17,19,23}and db(nr)==db(orr)
assert {k:cm[v]for k,v in C['definitions'].items()}=={'CanonicalC1Range23X17Y19':nr,'OldCompositionRange23X17Y19':orr}
# Complete Range guard/matrix/role audit. R carries graph membership row first.
def parts(j,x,y):
 dx,j=allguard(j,x);dy,matrix=allguard(j,y);appf,meet=imp(matrix);appx,appy=conj(meet)
 assert fv(dx)=={1,x}and fv(dy)=={1,y}and fv(appf)=={1,23,x,y}and fv(appx)=={1,17,x}and fv(appy)=={1,19,y}
 def app_row(k,row):
  nq,f=imp(k);assert f==F and ct[nq][0]=='Q';z=ct[ct[nq][1]][1];body,f=imp(ct[nq][2]);assert f==F;d,rest=conj(body);member,pair=conj(rest)
  assert member==R(row,z)and fv(d)=={1,z};return z,pair
 p,pair=app_row(appf,23);px,pairx=app_row(appx,17);py,pairy=app_row(appy,19)
 assert p==px==py and fv(pair)=={1,x,y,p}and fv(pairx)=={1,x,p}and fv(pairy)=={1,y,p}
 return {'Dx':dx,'Dy':dy,'Matrix':matrix,'Appf':appf,'AppX':appx,'AppY':appy,'Meet':meet,'PairBinder':p}
np=parts(nr,27,28);op=parts(orr,6,7);assert np['PairBinder']==29 and op['PairBinder']==5
NAME='canonicalC1Range23X17Y19ToOldCompositionRange';r=C['templates'][-1];assert C['roots']==[NAME]and r['name']==NAME and not r['parameters']and not r['guards']and cm[r['output']]==i(nr,orr)
assert len(r['proof'])==15512 and len(r['disequalities'])==115
for x,y in r['disequalities']:assert C['terms'][x][0]==C['terms'][y][0]=='NUM'and C['terms'][x][1]!=C['terms'][y][1]
assert all(z['rule']in('CALL','MP','GEN','SYM','H1')for z in r['proof'])
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(C);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in(0,12,24,36,48,60,72,84,96,108,114):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][k];reject(b,'missing_guard_'+str(k))
for mode in('reverse_endpoint','drop_source','claim_Fun','GEN_wrong','bad_alpha_actual','invented_ALPHA','selfMP','reverse_probe','drop_old_Dy','swap_old_class_apps','use_old_X_as_graph'):
 b=copy.deepcopy(C);sc=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 if mode=='reverse_endpoint':sc['output']=term('I',put(orr),put(nr))
 elif mode=='drop_source':sc['output']=put(orr)
 elif mode=='claim_Fun':sc['output']=term('I',put(cf),put(of));sc['proof'][sc['endpoint']]['formula']=sc['output']
 elif mode=='GEN_wrong':next(z for z in sc['proof']if z['rule']=='GEN')['args'][0]=term('NUM',17)
 elif mode=='bad_alpha_actual':next(z for z in sc['proof']if z['rule']=='CALL'and z['args'][0]=='nativeAlphaLiftQuantifiedInputs')['args'][1][0]=term('NUM',1)
 elif mode=='invented_ALPHA':sc['proof'][0]['rule']='ALPHA'
 elif mode=='selfMP':
  j,z=next((j,z)for j,z in enumerate(sc['proof'])if z['rule']=='MP');z['args'][0]=j
 elif mode=='reverse_probe':
  z=next(z for z in sc['proof']if z['rule']=='CALL'and z['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'));z['args'][0]='neighborhoodProbe4096To100'if z['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
 else:
  if mode=='drop_old_Dy':target=q(6,i(op['Dx'],q(7,op['Matrix'])))
  else:
   matrix=i(op['Appf'],And(op['AppY'],op['AppX']))if mode=='swap_old_class_apps'else i(op['AppX'],op['Meet'])
   target=q(6,i(op['Dx'],q(7,i(op['Dy'],matrix))))
  assert target!=orr;sc['output']=term('I',put(nr),put(target));sc['proof'][sc['endpoint']]['formula']=sc['output']
 reject(b,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_CANONICAL_RANGE_INPUT_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'templates':len(done),'literal_parent_templates':97,'canonical_C1_Fun_Range_Total':[8258,8142,8255],'old_actual_Fun_Range_Total':[34019,33260,34016],'canonical_outer_current_domain_binders':typing,'free_labels':[1,17,19,23],'Range_members':{'canonical':[27,28],'old':[6,7]},'root_rows':15512,'root_guards':115,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Exact canonical Range to old actual input Range only. Total, full Fun, witness normalization, C1/X0 and kernel completion remain separate.'}
assert report['seconds']<25
out=H/'c1-canonical-range-input-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
