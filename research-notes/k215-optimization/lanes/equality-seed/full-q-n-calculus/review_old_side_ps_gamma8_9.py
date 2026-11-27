"""Independent source and strict-native review of the old-side input PS Gamma8/9."""
from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';start=time.monotonic()
CP='f7d6767006986ae460281f06d979bd9b303e6b79aba40fbcc8affb6aab802b5a';SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,h):
 b=p.read_bytes();assert len(b)<3*1048576 and hashlib.sha256(b).hexdigest()==h;return json.loads(b)
c=load(M/'native-old-side-ps-gamma8-9-forward-certificate.json',CP);sp=load(H/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP);w=load(K/'native-c1-whole-witness-coordinate-certificate.json',WP);base=load(K/'native-neighborhood-probe-change-certificate.json',BP)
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

As=clauses(p02)[8:10];Bs=clauses(p01)[8:10];assert As==[si(841),si(924)]and Bs==[wi(7161),wi(7244)]
c2=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');c2i=import_terms(c2);assert old2==sub(c2i(18676),22,27)
D=lambda r:Q(2,I(R(1,2),R(r,2)))
def fields(a,par,sup,out,outs):
 dr,j=allD(a,par);ds,j=allD(j,sup);well,j=parts(j);od,j=exD(j,out);os,j=exD(j,outs);ow,flt=both(j);return [dr,ds,well,od,os,ow,flt]
def filter_fields(f):
 dx,j=allD(f,6);dy,j=allD(j,7);lr,rl=both(j);output,r=parts(lr);rr,oo=parts(rl);assert(output,r)==(oo,rr);initial,predicate=both(r);return dx,dy,output,initial,predicate
def fields2(a,par,sup,pb,sb,out,outs):
 d1,j=allD(a,par);d2,j=allD(j,sup);w1,j=parts(j);d3,j=allD(j,pb);d4,j=allD(j,sb);w2,j=parts(j);do,j=exD(j,out);ds,j=exD(j,outs);wo,flt=both(j);return [d1,d2,w1,d3,d4,w2,do,ds,wo,flt]
source_appA=filter_fields(fields(clauses(p02)[0],12,21,22,23)[-1])[4];source_appB=sub(source_appA,12,3)
target_appA=filter_fields(fields(clauses(p01)[0],20,12,27,28)[-1])[4];target_appB=sub(target_appA,20,22)
source_filters=[];target_filters=[];captures=[]
def subc(j,x,y):
 a=t[j]
 if a[0]=='NUM':return j
 if a[0]=='R':return R(*[y if t[k][1]==x else t[k][1]for k in a[1:]])
 if a[0]=='I':return I(subc(a[1],x,y),subc(a[2],x,y))
 assert a[0]=='Q';z=t[a[1]][1];b=a[2]
 if z==x or x not in fv(b):return j
 if z==y:
  zz=1+max(labs(b)|{x,y});captures.append((x,y,z,zz));b=subc(b,z,zz);z=zz
 return Q(z,subc(b,x,y))
@lru_cache(None)
def alpha_compare(a,b):
 if a==b:return
 aa=t[a];bb=t[b];assert aa[0]==bb[0]
 if aa[0]=='I':alpha_compare(aa[1],bb[1]);alpha_compare(aa[2],bb[2]);return
 assert aa[0]=='Q';x=t[aa[1]][1];y=t[bb[1]][1];assert y not in fv(aa[2])-{x};alpha_compare(subc(aa[2],x,y),bb[2])
for n,(A,B)in enumerate(zip(As,Bs)):
 assert fv(A)==fv(B)=={1,17};sf=fields2(A,12,21,3,14,22,23);tf=fields2(B,20,12,22,31,27,28)
 assert [sf[j]for j in(0,1,3,4,6,7)]==[D(j)for j in(12,21,3,14,22,23)]
 assert [tf[j]for j in(0,1,3,4,6,7)]==[D(j)for j in(20,12,22,31,27,28)]
 assert [fv(sf[j])for j in(2,5,8)]==[{1,12,21},{1,3,14},{1,22,23}]
 assert [fv(tf[j])for j in(2,5,8)]==[{1,20,12},{1,22,31},{1,27,28}]
 alpha_compare(A,B)
 fs=filter_fields(sf[-1]);ft=filter_fields(tf[-1]);assert fs[:2]==ft[:2]==(D(6),D(7));assert fs[3]==ft[3]and fv(fs[3])=={1,17,6,7}
 assert fv(fs[2])=={1,22,6,7}and fv(ft[2])=={1,27,6,7}
 iff=lambda a,b:AND(I(a,b),I(b,a));nb=AND(Q(100,iff(R(6,100),R(7,100))),Q(100,iff(R(100,6),R(100,7))))
 source_diag=sub(sub(source_appA,6,30),7,30);target_diag=sub(sub(target_appA,6,30),7,30)
 source_edge=sub(source_appB,6 if n==0 else 7,30);target_edge=sub(target_appB,6 if n==0 else 7,30)
 assert fv(source_diag)=={1,12,30}and fv(target_diag)=={1,20,30}
 assert fv(source_edge)=={1,3,30,7 if n==0 else 6}and fv(target_edge)=={1,22,30,7 if n==0 else 6}
 expected_source=AND(nb,EX(30,AND(D(30),AND(source_diag,source_edge))))
 expected_target=AND(nb,EX(30,AND(D(30),AND(target_diag,target_edge))))
 assert fs[4]==expected_source and ft[4]==expected_target
 source_filters.append(fs);target_filters.append(ft)
assert (3,22,22,101)in captures
for fs,ft in ((source_filters[0],source_filters[1]),(target_filters[0],target_filters[1])):assert fs[:4]==ft[:4]and fs[4]!=ft[4]
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
for z in ast.parse(reader.read_text()).body:
 if isinstance(z,ast.Assign)and isinstance(z.targets[0],ast.Tuple):break
 body.append(z)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
NAMES=['oldSidePSGamma'+str(n+8)+'SpecializedC2ToC1'for n in(0,1)]
def check(z):
 assert z['source_specialization_sha256']==SP and z['C1_witness_sha256']==WP and z['parent_certificate_sha256']==BP
 assert z['templates'][:97]==base['templates']and z['terms'][:len(base['terms'])]==base['terms']and len(z['templates'])==99
 assert z['roots']==NAMES and len(z['source_positions'])==2;iz=import_terms(z)
 for n,(A,B)in enumerate(zip(As,Bs)):
  r=z['templates'][97+n];pos=z['source_positions'][n]
  assert r['name']==NAMES[n]and r['parameters']==[]and r['guards']==[]
  assert iz(z['definitions']['SourceGamma'+str(n+8)])==A and iz(z['definitions']['TargetGamma'+str(n+8)])==B and iz(r['output'])==I(A,B)
  assert(pos['index'],pos['source_clause'],pos['target_clause'])==(n+8,[841,924][n],[7161,7244][n])
  assert pos['rows']==len(r['proof'])and pos['guards']==len(r['disequalities'])
  for a,b in r['disequalities']:assert z['terms'][a][0]==z['terms'][b][0]=='NUM'and z['terms'][a][1]!=z['terms'][b][1]
 done,sz,dp,ct=replay(z);assert not ct.get('CODE_ALIAS_R00',0);return done,sz,dp,ct
done,sz,dp,ct=check(c);negative=[]
for n in(0,1):
 for mode in('first_guard','HYP','self_MP','wrong_GEN','swap_inner_edge_orientation','unconditional_target','source_definition','wrong_clause'):
  bad=copy.deepcopy(c);r=bad['templates'][97+n];A,B=As[n],Bs[n]
  if mode.endswith('_guard'):r['disequalities'].pop({'first_guard':0,'middle_guard':len(r['disequalities'])//2,'last_guard':-1}[mode])
  elif mode in('HYP','SUBST'):r['proof'][0]['rule']=mode
  elif mode=='self_MP':
   j=next(j for j,z in enumerate(r['proof'])if z['rule']=='MP');r['proof'][j]['args'][0]=j
  elif mode=='future_GEN':
   j=next(j for j,z in enumerate(r['proof'])if z['rule']=='GEN');r['proof'][j]['args'][1]=j
  elif mode=='wrong_GEN':next(z for z in r['proof']if z['rule']=='GEN')['args'][0]=next(j for j,z in enumerate(bad['terms'])if z==['NUM',17])
  elif mode=='swap_inner_edge_orientation':r['output']=bad['templates'][98-n]['output']
  elif mode=='unconditional_target':r['output']=bad['definitions']['TargetGamma'+str(n+8)]
  elif mode=='source_definition':bad['definitions']['SourceGamma'+str(n+8)]=bad['definitions']['SourceGamma'+str(9-n)]
  elif mode=='wrong_clause':bad['source_positions'][n]['target_clause']=[7244,7161][n]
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
report={'status':'INDEPENDENT_FINITE_NATIVE_PASS','certificate_sha256':CP,'source_specialization_sha256':SP,'C1_witness_sha256':WP,'positions':[[8,841,7161],[9,924,7244]],'free_labels':[1,17],'parameter_binders':[[12,20],[21,12],[3,22],[14,31]],'actual_capture_events':sorted(set(captures)),'output_binders':[[22,27],[23,28]],'same_full_D_Well_filter_fields_after_paid_lexical_alignment':True,'literal_inner_witness_edge_distinction':True,'native_templates':len(done),'root_rows':[len(c['templates'][97+n]['proof'])for n in(0,1)],'guards':[len(c['templates'][97+n]['disequalities'])for n in(0,1)],'negative_controls':negative,'seconds':time.monotonic()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Only old-side PS Gamma8/9, not full P0, PS or U; no kernel claim.'}
with(H/'old-side-ps-gamma8-9-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
