"""Independent source and strict-native review of the old-side input PS Gamma10."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';start=time.monotonic()
CP='0128aac66776884f5377aca9c1b35d03872787367529889e6715df6a663fd3b9';SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,h):
 b=p.read_bytes();assert len(b)<3*1048576 and hashlib.sha256(b).hexdigest()==h;return json.loads(b)
c=load(M/'native-old-side-ps-gamma10-forward-certificate.json',CP);sp=load(H/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP);w=load(K/'native-c1-whole-witness-coordinate-certificate.json',WP);base=load(K/'native-neighborhood-probe-change-certificate.json',BP)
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
A=clauses(p02)[10];B=clauses(p01)[10];assert A==si(1035)and B==wi(7355)and fv(A)==fv(B)=={1,17}
# Independently bind the specialization's old-U source to the actual C2 whole witness.
c2=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');c2i=import_terms(c2);assert old2==sub(c2i(18676),22,27)
D=lambda r:Q(2,I(R(1,2),R(r,2)))
def fields1(a,p,s):
 _,j=allD(a,p);_,j=allD(j,s);_,j=parts(j);_,j=exD(j,22 if p==12 else 27);_,j=exD(j,23 if p==12 else 28);_,flt=both(j);return flt
def fields2(a,pa,ps,pb,bs,out,sup):
 d1,j=allD(a,pa);d2,j=allD(j,ps);w1,j=parts(j);d3,j=allD(j,pb);d4,j=allD(j,bs);w2,j=parts(j);do,j=exD(j,out);ds,j=exD(j,sup);wo,flt=both(j);return[d1,d2,w1,d3,d4,w2,do,ds,wo,flt]
def filt(j):
 dx,j=allD(j,6);dy,j=allD(j,7);lr,rl=both(j);l,r=parts(lr);rr,ll=parts(rl);assert(l,r)==(ll,rr);initial,predicate=both(r);return dx,dy,l,initial,predicate
sf=fields2(A,24,25,26,27,22,23);tf=fields2(B,24,32,26,3,27,28)
assert[sf[j]for j in(0,1,3,4,6,7)]==[D(z)for z in(24,25,26,27,22,23)]
assert[tf[j]for j in(0,1,3,4,6,7)]==[D(z)for z in(24,32,26,3,27,28)]
assert[fv(sf[j])for j in(2,5,8)]==[{1,24,25},{1,26,27},{1,22,23}]
assert[fv(tf[j])for j in(2,5,8)]==[{1,24,32},{1,26,3},{1,27,28}]
for x,y in zip(sf,tf):assert sub(sub(sub(sub(x,25,32),27,3),22,27),23,28)==y
fs=filt(sf[-1]);ft=filt(tf[-1]);assert fs[:2]==ft[:2]==(D(6),D(7))and fs[3]==ft[3]
source_base=filt(fields1(clauses(p02)[0],12,21))[4];target_base=filt(fields1(clauses(p01)[0],20,12))[4]
sourceA=sub(sub(source_base,12,24),7,30);sourceB=sub(sub(source_base,12,26),7,30)
targetA=sub(sub(target_base,20,24),7,30);targetB=sub(sub(target_base,20,26),7,30)
assert fv(sourceA)==fv(targetA)=={1,24,6,30}and fv(sourceB)==fv(targetB)=={1,26,6,30}
iff=lambda a,b:AND(I(a,b),I(b,a));nb=AND(Q(100,iff(R(6,100),R(7,100))),Q(100,iff(R(100,6),R(100,7))))
assert fs[4]==AND(nb,EX(30,AND(D(30),AND(sourceA,sourceB))))
assert ft[4]==AND(nb,EX(30,AND(D(30),AND(targetA,targetB))))
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for s in ast.parse(reader.read_text()).body:
 if isinstance(s,ast.Assign)and isinstance(s.targets[0],ast.Tuple):break
 body.append(s)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
NAME='oldSidePSGamma10SpecializedC2ToC1';expected_positions={'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'clause_index':10,'source_clause':1035,'target_clause':7355}
def check(z):
 assert z['source_specialization_sha256']==SP and z['C1_witness_sha256']==WP and z['parent_certificate_sha256']==BP
 assert z['templates'][:97]==base['templates']and z['terms'][:len(base['terms'])]==base['terms']and len(z['templates'])==98
 assert z['roots']==[NAME]and z['source_positions']==expected_positions
 iz=import_terms(z);r=z['templates'][-1];assert r['name']==NAME and r['parameters']==[]and r['guards']==[]
 assert iz(z['definitions']['SourceGamma10'])==A and iz(z['definitions']['TargetGamma10'])==B and iz(r['output'])==I(A,B)
 for a,b in r['disequalities']:assert z['terms'][a][0]==z['terms'][b][0]=='NUM'and z['terms'][a][1]!=z['terms'][b][1]
 done,sz,dp,ct=replay(z);assert not ct.get('CODE_ALIAS_R00',0);return done,sz,dp,ct
done,sz,dp,ct=check(c);negative=[]
for mode in('source_pin','target_pin','wrong_clause_index','wrong_source_clause','wrong_target_clause','source_definition','target_definition','reverse_output','unconditional_target','first_guard','parent_changed','HYP','SUBST','ALIAS','self_MP','future_GEN','wrong_GEN','drop_last_row','wrong_root_name'):
 bad=copy.deepcopy(c);r=bad['templates'][-1]
 if mode=='source_pin':bad['source_specialization_sha256']='0'*64
 elif mode=='target_pin':bad['C1_witness_sha256']='0'*64
 elif mode=='wrong_clause_index':bad['source_positions']['clause_index']=9
 elif mode=='wrong_source_clause':bad['source_positions']['source_clause']=1034
 elif mode=='wrong_target_clause':bad['source_positions']['target_clause']=7354
 elif mode=='source_definition':bad['definitions']['SourceGamma10']=bad['definitions']['TargetGamma10']
 elif mode=='target_definition':bad['definitions']['TargetGamma10']=bad['definitions']['SourceGamma10']
 elif mode=='reverse_output':
  bad['terms'].append(['I',bad['definitions']['TargetGamma10'],bad['definitions']['SourceGamma10']]);r['output']=len(bad['terms'])-1
 elif mode=='unconditional_target':r['output']=bad['definitions']['TargetGamma10']
 elif mode.endswith('_guard'):r['disequalities'].pop({'first_guard':0,'middle_guard':len(r['disequalities'])//2,'last_guard':-1}[mode])
 elif mode=='parent_changed':bad['templates'][0]['output']=bad['definitions']['SourceGamma10']
 elif mode in('HYP','SUBST','ALIAS'):r['proof'][0]['rule']=mode
 elif mode=='self_MP':
  j=next(j for j,z in enumerate(r['proof'])if z['rule']=='MP');r['proof'][j]['args'][0]=j
 elif mode=='future_GEN':
  j=next(j for j,z in enumerate(r['proof'])if z['rule']=='GEN');r['proof'][j]['args'][1]=j
 elif mode=='wrong_GEN':next(z for z in r['proof']if z['rule']=='GEN')['args'][0]=next(j for j,z in enumerate(bad['terms'])if z==['NUM',17])
 elif mode=='drop_last_row':r['proof'].pop()
 else:r['name']='unprovedWholePS'
 try:check(bad)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('corruption accepted',mode))
assert time.monotonic()-start<25
report={'status':'INDEPENDENT_FINITE_NATIVE_PASS','certificate_sha256':CP,'source_specialization_sha256':SP,'C1_witness_sha256':WP,'source_positions':expected_positions,'source_free_labels':[1,17],'parameter_binders':[[24,24],[25,32],[26,26],[27,3]],'paid_existential_binders':[[22,27],[23,28]],'same_D_Well_filter_after_lexical_alignment':True,'filter_semantics':'App(output,x,y) iff (App(17,x,y) AND Nb100(x,y) AND ExD z(App(24,x,z) AND App(26,x,z))), with original conjunction association','native_templates':len(done),'root_rows':len(c['templates'][-1]['proof']),'guards':len(c['templates'][-1]['disequalities']),'negative_controls':negative,'seconds':time.monotonic()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Only old-side PS Gamma10, not full P0, PS or U; no kernel claim.'}
with(H/'old-side-ps-gamma10-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
