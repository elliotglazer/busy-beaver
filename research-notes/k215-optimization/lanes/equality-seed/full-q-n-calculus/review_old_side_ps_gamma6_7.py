"""Independent source and strict-native review of the old-side input PS Gamma6/7."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';start=time.monotonic()
CP='fc9cb41c4201b8f685f9883c4cf35a492145546d7216873c68e39ab72877acd7';SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,h):
 b=p.read_bytes();assert len(b)<3*1048576 and hashlib.sha256(b).hexdigest()==h;return json.loads(b)
c=load(M/'native-old-side-ps-gamma6-7-forward-certificate.json',CP);sp=load(H/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP);w=load(K/'native-c1-whole-witness-coordinate-certificate.json',WP);base=load(K/'native-neighborhood-probe-change-certificate.json',BP)
t=[];ix={}
def node(*a):
 if a not in ix:ix[a]=len(t);t.append(a)
 return ix[a]
def import_terms(c):
 @lru_cache(None)
 def imp(j):
  a=c['terms'][j];return node(*a)if a[0]in('NUM','VAR')else node(a[0],imp(a[1]),imp(a[2]))
 return imp
num=lambda v:node('NUM',v);I=lambda a,b:node('I',a,b);Q=lambda v,a:node('Q',num(v),a);R=lambda a,b:node('R',num(a),num(b));F=num(1)
N=lambda a:I(a,F);AND=lambda a,b:N(I(a,N(b)));EX=lambda v,a:N(Q(v,N(a)))
def parts(j):assert t[j][0]=='I';return t[j][1:]
def both(j):a,f=parts(j);assert f==F;a,nb=parts(a);b,f=parts(nb);assert f==F;return a,b
def allD(j,z):a=t[j];assert a[0]=='Q'and t[a[1]]==('NUM',z);return parts(a[2])
def exD(j,z):q,f=parts(j);assert f==F;a=t[q];assert a[0]=='Q'and t[a[1]]==('NUM',z);b,f=parts(a[2]);assert f==F;return both(b)
@lru_cache(None)
def fv(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]=='R':return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{t[a[1]][1]}
@lru_cache(None)
def labs(j):
 a=t[j]
 if a[0]=='NUM':return frozenset()
 if a[0]=='R':return frozenset(t[k][1]for k in a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 assert a[0]=='Q';return labs(a[2])|{t[a[1]][1]}
@lru_cache(None)
def sub(j,x,y):
 a=t[j]
 if a[0]=='NUM':return j
 if a[0]=='R':return R(*[y if t[k][1]==x else t[k][1]for k in a[1:]])
 if a[0]=='I':return I(sub(a[1],x,y),sub(a[2],x,y))
 assert a[0]=='Q';z=t[a[1]][1];b=a[2]
 if z==x or x not in fv(b):return j
 if z==y:
  z0=1+max(labs(b)|{x,y});b=sub(b,z,z0);z=z0
 return Q(z,sub(b,x,y))
si=import_terms(sp);wi=import_terms(w);ci=import_terms(c)
Hprime=si(sp['definitions']['CaptureSafeFree27Instance']);old2,_=parts(Hprime)
root=next(z for z in w['templates']if z['name']==w['roots'][0]);_,j=parts(wi(root['output']));_,j=exD(j,27);typed_support,pair=exD(j,28);_,j=both(typed_support);_,j=both(j);_,j=both(j);old1,_=both(j);assert old1==wi(18676)
def p_input(U):
 _,b=allD(U,40);_,b=allD(b,41);well,b=parts(b);p,_=parts(b);return p
ps2=p_input(old2);ps1=p_input(old1);assert ps2==si(1071)and ps1==wi(7436)
def p0(p,s):
 _,b=allD(p,17);_,b=allD(b,s);well,b=parts(b);subset,b=parts(b);return b
p02=p0(ps2,20);p01=p0(ps1,21);assert p02==si(1065)and p01==wi(7385)
def clauses(j):
 out=[]
 for _ in range(10):a,j=both(j);out.append(a)
 return out+[j]

As=clauses(p02)[6:8];Bs=clauses(p01)[6:8];assert As==[si(621),si(695)]and Bs==[wi(6941),wi(7015)]
c2=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');c2i=import_terms(c2);assert old2==sub(c2i(18676),22,27)
D=lambda r:Q(2,I(R(1,2),R(r,2)))
def fields(a,par,sup,out,outs):
 dr,j=allD(a,par);ds,j=allD(j,sup);well,j=parts(j);od,j=exD(j,out);os,j=exD(j,outs);ow,flt=both(j);return [dr,ds,well,od,os,ow,flt]
def filter_fields(f):
 dx,j=allD(f,6);dy,j=allD(j,7);lr,rl=both(j);output,r=parts(lr);rr,oo=parts(rl);assert(output,r)==(oo,rr);initial,predicate=both(r);return dx,dy,output,initial,predicate
source_filters=[];target_filters=[]
for n,(A,B)in enumerate(zip(As,Bs)):
 assert fv(A)==fv(B)=={1,17};sf=fields(A,12,21,22,23);tf=fields(B,20,12,27,28)
 assert sf[:2]==[D(12),D(21)]and tf[:2]==[D(20),D(12)]
 assert sf[3:5]==[D(22),D(23)]and tf[3:5]==[D(27),D(28)]
 for a,b in zip(sf,tf):assert sub(sub(sub(sub(a,12,20),21,12),22,27),23,28)==b
 assert fv(sf[2])=={1,12,21}and fv(tf[2])=={1,20,12}
 assert fv(sf[5])=={1,22,23}and fv(tf[5])=={1,27,28}
 fs=filter_fields(sf[-1]);ft=filter_fields(tf[-1]);assert fs[:2]==ft[:2]==(D(6),D(7))
 assert fs[3]==ft[3]and fv(fs[3])=={1,17,6,7}
 assert fv(fs[2])=={1,22,6,7}and fv(ft[2])=={1,27,6,7}
 assert fv(fs[4])=={1,12,6+n}and fv(ft[4])=={1,20,6+n}
 source_filters.append(fs);target_filters.append(ft)
source_parameter_app=filter_fields(fields(clauses(p02)[0],12,21,22,23)[-1])[4]
target_parameter_app=filter_fields(fields(clauses(p01)[0],20,12,27,28)[-1])[4]
assert source_filters[0][4]==sub(source_parameter_app,7,6)and source_filters[1][4]==sub(source_parameter_app,6,7)
assert target_filters[0][4]==sub(target_parameter_app,7,6)and target_filters[1][4]==sub(target_parameter_app,6,7)
for fs,ft in ((source_filters[0],source_filters[1]),(target_filters[0],target_filters[1])):assert fs[:4]==ft[:4]
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for z in ast.parse(reader.read_text()).body:
 if isinstance(z,ast.Assign)and isinstance(z.targets[0],ast.Tuple):break
 body.append(z)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
NAMES=['oldSidePSGamma'+str(n+6)+'SpecializedC2ToC1'for n in(0,1)]
def check(z):
 assert z['source_specialization_sha256']==SP and z['C1_witness_sha256']==WP and z['parent_certificate_sha256']==BP
 assert z['templates'][:97]==base['templates']and z['terms'][:len(base['terms'])]==base['terms']and len(z['templates'])==99
 assert z['roots']==NAMES and len(z['source_positions'])==2;iz=import_terms(z)
 for n,(A,B)in enumerate(zip(As,Bs)):
  r=z['templates'][97+n];pos=z['source_positions'][n]
  assert r['name']==NAMES[n]and r['parameters']==[]and r['guards']==[]
  assert iz(z['definitions']['SourceGamma'+str(n+6)])==A and iz(z['definitions']['TargetGamma'+str(n+6)])==B and iz(r['output'])==I(A,B)
  assert(pos['index'],pos['source_clause'],pos['target_clause'])==(n+6,[621,695][n],[6941,7015][n])
  assert pos['rows']==len(r['proof'])and pos['guards']==len(r['disequalities'])
  for a,b in r['disequalities']:assert z['terms'][a][0]==z['terms'][b][0]=='NUM'and z['terms'][a][1]!=z['terms'][b][1]
 done,sz,dp,ct=replay(z);assert not ct.get('CODE_ALIAS_R00',0);return done,sz,dp,ct
done,sz,dp,ct=check(c);negative=[]
for n in(0,1):
 for mode in('first_guard','HYP','SUBST','self_MP','future_GEN','wrong_GEN','swap_diagonal_coordinate','unconditional_target','source_definition','wrong_clause','drop_first_parameter_domain','drop_second_parameter_domain'):
  bad=copy.deepcopy(c);r=bad['templates'][97+n];A,B=As[n],Bs[n]
  if mode.endswith('_guard'):r['disequalities'].pop({'first_guard':0,'middle_guard':len(r['disequalities'])//2,'last_guard':-1}[mode])
  elif mode in('HYP','SUBST'):r['proof'][0]['rule']=mode
  elif mode=='self_MP':
   j=next(j for j,z in enumerate(r['proof'])if z['rule']=='MP');r['proof'][j]['args'][0]=j
  elif mode=='future_GEN':
   j=next(j for j,z in enumerate(r['proof'])if z['rule']=='GEN');r['proof'][j]['args'][1]=j
  elif mode=='wrong_GEN':next(z for z in r['proof']if z['rule']=='GEN')['args'][0]=next(j for j,z in enumerate(bad['terms'])if z==['NUM',17])
  elif mode=='swap_diagonal_coordinate':r['output']=bad['templates'][98-n]['output']
  elif mode=='unconditional_target':r['output']=bad['definitions']['TargetGamma'+str(n+6)]
  elif mode=='source_definition':bad['definitions']['SourceGamma'+str(n+6)]=bad['definitions']['SourceGamma'+str(7-n)]
  elif mode=='wrong_clause':bad['source_positions'][n]['target_clause']=[7015,6941][n]
  else:
   d1,inner=allD(B,20);d2,payload=allD(inner,12);altered=Q(20,inner)if mode=='drop_first_parameter_domain'else Q(20,I(d1,Q(12,payload)))
   @lru_cache(None)
   def exp(j):
    a=t[j];v=list(a)if a[0]in('NUM','VAR')else[a[0],exp(a[1]),exp(a[2])]
    try:return bad['terms'].index(v)
    except ValueError:bad['terms'].append(v);return len(bad['terms'])-1
   r['output']=exp(I(A,altered))
  try:check(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append([n,mode])
  else:raise AssertionError(('corruption accepted',n,mode))
assert time.monotonic()-start<25
report={'status':'INDEPENDENT_FINITE_NATIVE_PASS','certificate_sha256':CP,'source_specialization_sha256':SP,'C1_witness_sha256':WP,'positions':[[6,621,6941],[7,695,7015]],'free_labels':[1,17],'parameter_binders':[[12,20],[21,12]],'output_binders':[[22,27],[23,28]],'same_full_D_Well_filter_fields_after_paid_lexical_alignment':True,'literal_first_second_diagonal_distinction':True,'native_templates':len(done),'root_rows':[len(c['templates'][97+n]['proof'])for n in(0,1)],'guards':[len(c['templates'][97+n]['disequalities'])for n in(0,1)],'negative_controls':negative,'seconds':time.monotonic()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Only old-side PS Gamma6/7, not full P0, PS or U; no kernel claim.'}
with(H/'old-side-ps-gamma6-7-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
