"""Independent exact-source/native audit of C1 output Range and Total children."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic()
HERE=Path(__file__).resolve().parent;W=HERE.parents[1]
H=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative'
SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
CP={'range':'7251d5460b2b64cf68043fe043c614507c8b415851563fc4180ac8630f4e609d',
'total':'b62ed3db1c9b19df25cb90c2049d9bc1ffab2373a6d81d8a72f624cd80b26bef'}
NOTES={'range':'9df26680c5dcdd98e97539e25b440c0cabbdd605bf2e89ce51a3c2fd09090497',
'total':'27f91375a7888c60d0ccf14c0b2a34a73ed8bbe63c45e4be9f7a6602c0526a7e'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
S=load(K/'x0-full-definition-block-v1.json',SP)
O=load(K/'native-c1-whole-witness-coordinate-certificate.json',OP)
P=load(K/'native-neighborhood-probe-change-certificate.json',PP)
C={s:load(H/('native-c1-output-'+s+'-forward-certificate.json'),p)for s,p in CP.items()}
for s,p in NOTES.items():
 raw=(H/('native-c1-output-'+s+'-forward-proof.txt')).read_bytes()
 assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==p
ct=[];pool={};bt=[];bp={}
SOURCE_READER='1f4a056f37a04ae485b5f02a4a3bcd77459b0b986d4fd060d6b20fdd9363a08d'
old_reader=H/'check-c1-compose-output-app-independent.py'
assert hashlib.sha256(old_reader.read_bytes()).hexdigest()==SOURCE_READER
u=H/'check-native-actual-c2-constant-edge-independent.py'
UP='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
assert hashlib.sha256(u.read_bytes()).hexdigest()==UP
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));R=lambda x,y:mk('R',num(x),num(y))
sm=canon(S['terms']);om=canon(O['terms'])
# Recover actual Compose fields from the entire original witness/C1 output.
j=sm[S['roots']['X0Composition_X17']]
for row,sup,n in ((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 _,j=allguard(j,row);_,j=allguard(j,sup)
 for _ in range(n):_,j=imp(j)
_,output=imp(j);assert output==sm[9426]
d27,j=conj(exists(output,27));d28,j=conj(exists(j,28))
assert(d27,d28)==(sm[589],sm[594])
for expected in (2210,7079,9325):
 field,j=conj(j);assert field==sm[expected]
nfun,ncompose=conj(j);assert nfun==sm[9385] and ncompose==sm[9402]
os=next(s for s in O['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
premise,oldout=imp(om[os['output']])
assert premise==om[34377]
od27,j=conj(exists(oldout,27));oldbundle,graphs=conj(exists(j,28))
ofun,ocompose=conj(graphs)
assert ofun==om[34205] and ocompose==om[32530]

orr,ot=conj(ofun);nr,nt=conj(nfun)
assert(orr,ot,nr,nt)==(om[34179],om[34202],sm[9350],sm[9382])
Iff=lambda a,b:And(i(a,b),i(b,a))
def Nb(x,y,p):return And(q(p,Iff(R(x,p),R(y,p))),q(p,Iff(R(p,x),R(p,y))))
def D(x,p):return q(p,i(R(1,p),R(x,p)))
def app_role(k,row,coords):
 nq,f=imp(k);assert f==F and ct[nq][0]=='Q'
 p=ct[ct[nq][1]][1];body,f=imp(ct[nq][2]);assert f==F
 d,rest=conj(body);member,pair=conj(rest)
 assert member==R(row,p) and fv(d)=={1,p} and fv(pair)=={1,p}|set(coords)
 assert fv(k)=={1,row}|set(coords)
 return p
def range_parts(j,x,y,old):
 dx,j=allguard(j,x);dy,matrix=allguard(j,y)
 appf,meet=imp(matrix);appx,appz=conj(meet)
 assert dx==D(x,2 if old else x+1) and dy==D(y,2 if old else y+1)
 ps=[app_role(appf,27,(x,y)),app_role(appx,17,(x,)),app_role(appz,21,(y,))]
 assert ps==([5]*3 if old else[31]*3)
 return {'Dx':dx,'Dy':dy,'Matrix':matrix,'Appf':appf,'AppX':appx,'AppZ':appz,'Meet':meet,'PairBinders':ps}
def total_parts(j,x,y,z,probe,old):
 dx,j=allguard(j,x);source,ex=imp(j);dy,j=conj(exists(ex,y))
 appxy,uniq=conj(j);dz,uniqueBody=allguard(uniq,z);appxz,eq=imp(uniqueBody)
 assert eq==Nb(z,y,probe)
 assert dx==D(x,2 if old else x+1) and dy==D(y,2 if old else y+1) and dz==D(z,2 if old else z+1)
 assert app_role(source,17,(x,))==(5 if old else 30)
 assert app_role(appxy,27,(x,y))==(5 if old else 31)
 assert app_role(appxz,27,(x,z))==(5 if old else 32)
 return {'Dx':dx,'SourceClass':source,'Existential':ex,'Dy':dy,'Appxy':appxy,
 'Uniqueness':uniq,'Dz':dz,'UniqueBody':uniqueBody,'Appxz':appxz,'Equality':eq}
orparts=range_parts(orr,6,7,True);nrparts=range_parts(nr,29,30,False)
otparts=total_parts(ot,6,7,13,100,True);ntparts=total_parts(nt,29,30,31,4096,False)
assert fv(orr)==fv(nr)=={1,17,21,27} and fv(ot)==fv(nt)=={1,17,27}
assert 21 not in fv(nt) and 21 not in fv(ot)
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
CORE='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
assert hashlib.sha256((W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py').read_bytes()).hexdigest()==CORE
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(rp)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env)
replay=env['ns']['replay']
EXPECTED={
'range':{'name':'oldC1OutputRange27X17Z21ToCanonicalRange','rows':19051,'guards':133,'old':orr,'new':nr,
 'defs':{'OldC1OutputRange27X17Z21':orr,'CanonicalC1OutputRange27X17Z21':nr},
 'fields':{'old_Range_source_term':34179,'actual_Range_source_term':9350,'separate_old_Total_source_term':34202,'separate_actual_Total_source_term':9382}},
'total':{'name':'oldC1OutputTotal27X17ToCanonicalTotal','rows':23152,'guards':153,'old':ot,'new':nt,
 'defs':{'OldC1OutputTotal27X17':ot,'CanonicalC1OutputTotal27X17':nt},
 'fields':{'old_Total_source_term':34202,'actual_Total_source_term':9382,'separate_old_Range_source_term':34179,'separate_actual_Range_source_term':9350}}
}
def check(c,side):
 assert time.monotonic()-START<25
 e=EXPECTED[side];s=c['templates'][-1];cm=canon(c['terms'])
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['full_x0_sha256']==SP
 assert c['templates'][:97]==P['templates'] and len(c['templates'])==98
 assert c['terms'][:len(P['terms'])]==P['terms'] and c['source_pin']==P['source_pin']
 for k in ('parent_q219_library_sha256','pure_adapter_sha256'):assert c[k]==P[k]
 assert c['old_output_Fun_source_term']==34205 and c['actual_output_Fun_source_term']==9385
 for k,v in e['fields'].items():assert c[k]==v
 assert{k:cm[v]for k,v in c['definitions'].items()}==e['defs']
 assert c['roots']==[e['name']] and s['name']==e['name']
 assert not s['parameters'] and not s['guards'] and cm[s['output']]==i(e['old'],e['new'])
 assert len(s['proof'])==e['rows']
 ds=[]
 for x,y in s['disequalities']:
  tx,ty=c['terms'][x],c['terms'][y]
  assert tx[0]==ty[0]=='NUM' and type(tx[1])is int and type(ty[1])is int and tx[1]!=ty[1]
  ds.append(tuple(sorted((tx[1],ty[1]))))
 assert len(ds)==len(set(ds))==e['guards']
 allowed={s['name']for s in P['templates']}
 assert all(r['args'][0]in allowed for r in s['proof']if r['rule']=='CALL')
 assert not any(r['rule']in('HYP','GATE','CODE_ALIAS_R00','SUBST')for s in c['templates']for r in s['proof'])
 done,sizes,depths,counts=replay(c);assert len(done)==98
 return {'templates':len(done),'rows':len(s['proof']),'terms':len(c['terms']),
 'guards':len(ds),'rules':dict(Counter(r['rule']for r in s['proof'])),'expanded_depth':depths[e['name']]}
results={side:check(c,side)for side,c in C.items()}
negatives=[]
def putter(ts):
 ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 @lru_cache(None)
 def put(j):
  t=ct[j];return term(*t)if t[0]in('NUM','VAR')else term(t[0],put(t[1]),put(t[2]))
 return term,put
def reject(c,side,label,native=True):
 assert time.monotonic()-START<25
 try:replay(c)if native else check(c,side)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negatives.append(side+':'+label)
 else:raise AssertionError(('corruption accepted',side,label))
for side,cert in C.items():
 e=EXPECTED[side]
 for mode in ('wrong_source_pin','reverse','drop_input','full_Fun','other_child','input_Fun_child','HYP',
 'SUBST','selfMP','forward_GEN','wrong_graph_GEN','reverse_probe','future_CALL'):
  c=copy.deepcopy(cert);s=c['templates'][-1];term,put=putter(c['terms']);native=True
  if mode=='wrong_source_pin':c['source_witness_sha256']='0'*64;native=False
  elif mode in ('reverse','drop_input','full_Fun','other_child','input_Fun_child'):
   if mode=='reverse':out=i(e['new'],e['old'])
   elif mode=='drop_input':out=e['new']
   elif mode=='full_Fun':out=i(ofun,nfun)
   elif mode=='other_child':other=EXPECTED['total'if side=='range'else'range'];out=i(other['old'],other['new'])
   else:out=i(om[33260],sm[8142])if side=='range'else i(om[34016],sm[8255])
   s['output']=put(out);s['proof'][s['endpoint']]['formula']=s['output']
  elif mode in ('HYP','SUBST'):s['proof'][0]['rule']=mode
  elif mode=='selfMP':
   j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='forward_GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  elif mode=='wrong_graph_GEN':next(r for r in s['proof']if r['rule']=='GEN')['args'][0]=term('NUM',27)
  elif mode=='reverse_probe':
   r=next(r for r in s['proof']if r['rule']=='CALL'and r['args'][0]in('neighborhoodProbe100To4096','neighborhoodProbe4096To100'))
   r['args'][0]='neighborhoodProbe4096To100'if r['args'][0]=='neighborhoodProbe100To4096'else'neighborhoodProbe100To4096'
  else:next(r for r in s['proof']if r['rule']=='CALL')['args'][0]=s['name']
  reject(c,side,mode,native)
 for k in (0,e['guards']//2,e['guards']-1):
  c=copy.deepcopy(cert);del c['templates'][-1]['disequalities'][k];reject(c,side,'missing_guard_'+str(k))
# Precise witness/domain mutations in the TOTAL conclusion, not name-only tests.
p=ntparts
for mode in ('omit_Dx','omit_Dy','omit_Dz','omit_uniqueness','half_Nb','wrong_chosen_reference'):
 if mode=='omit_Dz':unique=q(31,p['UniqueBody'])
 elif mode=='half_Nb':unique=q(31,i(p['Dz'],i(p['Appxz'],conj(p['Equality'])[0])))
 elif mode=='wrong_chosen_reference':unique=q(31,i(p['Dz'],i(p['Appxz'],Nb(31,29,4096))))
 else:unique=p['Uniqueness']
 core=p['Appxy']if mode=='omit_uniqueness'else And(p['Appxy'],unique)
 ex=neg(q(30,neg(core if mode=='omit_Dy'else And(p['Dy'],core))))
 body=i(p['SourceClass'],ex)
 wrong=q(29,body if mode=='omit_Dx'else i(p['Dx'],body));assert wrong!=nt
 c=copy.deepcopy(C['total']);s=c['templates'][-1];term,put=putter(c['terms'])
 s['output']=put(i(ot,wrong));s['proof'][s['endpoint']]['formula']=s['output']
 reject(c,'total',mode)
# Exact RANGE target roles/domain, including both class memberships.
p=nrparts
for mode in ('omit_Dy','omit_target_class','source_class_as_graph'):
 matrix=i(p['Appf'],p['AppX'])if mode=='omit_target_class'else(i(p['AppX'],p['Meet'])if mode=='source_class_as_graph'else p['Matrix'])
 wrong=q(29,i(p['Dx'],q(30,matrix if mode=='omit_Dy'else i(p['Dy'],matrix))));assert wrong!=nr
 c=copy.deepcopy(C['range']);s=c['templates'][-1];term,put=putter(c['terms'])
 s['output']=put(i(orr,wrong));s['proof'][s['endpoint']]['formula']=s['output']
 reject(c,'range',mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_OUTPUT_RANGE_TOTAL_CHILDREN_PASS',
 'certificate_pins':CP,'note_pins':NOTES,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'syntax_helper_sha256':UP,'reader_sha256':RP,'reader_core_sha256':CORE,'source_sha256':SP,
 'whole_witness_sha256':OP,'parent_sha256':PP,'source_Fun_Range_Total':[34205,34179,34202],
 'literal_Fun_Range_Total':[9385,9350,9382],'same_output_witness':[27,28],
 'range_free_labels':[1,17,21,27],'total_free_labels':[1,17,27],
 'range_binders':{'old':[6,7],'literal':[29,30]},'total_binders_probes':{'old':[6,7,13,100],'literal':[29,30,31,4096]},
 'explicit_D':'old Q2(R(1,2)->R(v,2)); literal Q(v+1)(R(1,v+1)->R(v,v+1))',
 'uniqueness':'Both incoming and outgoing neighborhood biconditionals Nb(z,y), with y the same existential witness',
 'checks':results,'negative_controls':negatives,'seconds':time.monotonic()-START,
 'scope':'Two exact finite old-to-literal output Range and Total children only. No assembled Fun, whole witness consumption, Compose/P/U/C1 or Lean/MM0 theorem.'}
assert report['seconds']<25
out=HERE/'c1-output-range-total-independent-check.json';assert not out.exists()
out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
