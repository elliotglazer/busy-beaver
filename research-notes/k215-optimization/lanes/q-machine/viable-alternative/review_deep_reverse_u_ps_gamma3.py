"""Independent exact-scope review of deep reverse U-input PS Gamma3."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';start=time.monotonic()
LP='245b6b55f5566c2c9ea42d3a85146954a68ef136c2c91baba9a8970841d00640';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
spec={'outer':(M/'native-u-ps-gamma3-outer-certificate.json','c8cc4a889e38b19cd3ec67fee5d2cb426c91a85725d3bc3481c3e0cde2e4c181'),'well_output':(M/'native-u-ps-gamma8-well-certificate.json','15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788'),'well_param':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),'well_second':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),'app':(M/'native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(M/'native-u-ps-gamma3-reverse-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);P=load(K/'native-neighborhood-probe-change-certificate.json',BP);parents={k:load(p,pin)for k,(p,pin)in spec.items()}
# Shared independent representation. Local proof terms are never mutated by checking.
ts=[];ix={}
def mk(*t):
 if t not in ix:ix[t]=len(ts);ts.append(t)
 return ix[t]
def import_(c,root,binding=()):
 mp=dict(binding)
 @lru_cache(None)
 def go(i):
  if i in mp:return mp[i]
  t=c['terms'][i]
  if t[0]=='NUM':assert type(t[1])is int and t[1]>=0;return mk(*t)
  assert t[0]in('I','Q','R','E'),('unbound variable',t)
  return mk(t[0],go(t[1]),go(t[2]))
 return go(root)
N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda x,a:mk('Q',N(x),a);R=lambda x,y:mk('R',N(x),N(y));Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:Not(Q(x,Not(a)));Or=lambda a,b:I(Not(a),b)
def im(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):p,f=im(j);assert f==F;a,n=im(p);b,f=im(n);assert f==F;return a,b
def ex(j,z):q,f=im(j);assert f==F;assert ts[q][0]=='Q'and ts[ts[q][1]]==('NUM',z);b,f=im(ts[q][2]);assert f==F;return b
def ad(j,z):t=ts[j];assert t[0]=='Q'and ts[t[1]]==('NUM',z);return im(t[2])
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
def rename_free(j,x,y):
 if x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return R(*(y if ts[v][1]==x else ts[v][1]for v in t[1:]))
 if t[0]=='I':return I(rename_free(t[1],x,y),rename_free(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];assert z!=x and z!=y,('would capture',x,y,z);return Q(z,rename_free(t[2],x,y))


def nthconj(j,n):
 for _ in range(n):_,j=both(j)
 return both(j)[0]
# Recover P(S) as a genuine U antecedent on each side.
j=import_(X,13199)
for v in(24,25):_,j=ad(j,v)
_,j=im(j);ps,_=im(j);assert ps==import_(X,12236)
for v in(26,27):_,ps=ad(ps,v)
_,ps=im(ps);_,newp0=im(ps);assert newp0==import_(X,12230)
B=nthconj(newp0,3);assert B==import_(X,11767)
j=import_(O,18676)
for v in(40,41):_,j=ad(j,v)
_,j=im(j);ps,_=im(j);assert ps==import_(O,7436)
for v in(17,20):_,ps=ad(ps,v)
_,ps=im(ps);_,oldp0=im(ps);assert oldp0==import_(O,7385)
oldgamma=nthconj(oldp0,3);assert oldgamma==import_(O,6756)
@lru_cache(None)
def labs(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]=='R':return frozenset(ts[a][1]for a in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 return labs(t[2])|{ts[t[1]][1]}
@lru_cache(None)
def safe(j,x,y):
 if x==y or x not in fv(j):return j
 t=ts[j]
 if t[0]=='R':return R(*(y if ts[a][1]==x else ts[a][1]for a in t[1:]))
 if t[0]=='I':return I(safe(t[1],x,y),safe(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];body=t[2]
 if z==x:return j
 if z==y:
  fresh=max({x,y}|set(labs(body)))+1;return Q(fresh,safe(safe(body,y,fresh),x,y))
 return Q(z,safe(body,x,y))
common=safe(oldp0,17,26);A=nthconj(common,3);assert A==safe(oldgamma,17,26)and fv(A)==fv(B)=={1,26}
assert A==rename_free(oldgamma,17,26)
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
def Nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def Sing(x,s):return All(10,Iff(R(s,10),Nb(10,x)))
def Double(x,y,s):return All(10,Iff(R(s,10),Or(Nb(10,x),Nb(10,y))))
def Pair(x,y,p):return ExD(8,ExD(9,And(Sing(x,8),And(Double(x,y,9),Double(8,9,p)))))
def App(row,x,y):return ExD(5,And(R(row,5),Pair(x,y,5)))
def Well(row,s):return All(5,All(6,All(7,I(And(R(row,5),Pair(6,7,5)),And(R(s,6),R(s,7))))))



def Filter(row,out,param,second):return All(6,All(7,Iff(App(out,6,7),And(App(row,6,7),And(App(param,6,7),App(second,6,7))))))
def MemberAlignedFilter(row,out,param,second):return All(34,All(35,Iff(App(out,34,35),And(App(row,34,35),And(App(param,34,35),App(second,34,35))))))
assert A==All(12,All(21,I(Well(12,21),All(3,All(14,I(Well(3,14),ExD(22,ExD(23,And(Well(22,23),Filter(26,22,12,3))))))))))
middle=All(28,All(29,I(Well(28,29),All(30,All(31,I(Well(30,31),ExD(32,ExD(33,And(Well(32,33),MemberAlignedFilter(26,32,28,30))))))))))

def hd(x,d):q=19+d;return Q(q,I(R(1,q),R(x,q)))
def ha(d,fn):v=19+d;return Q(v,I(hd(v,d+1),fn(v,d+1)))
def he(d,fn):v=19+d;return Ex(v,And(hd(v,d+1),fn(v,d+1)))
def hs(x,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Nb(k,x,4096)))
def hb(x,y,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Or(Nb(k,x,4096),Nb(k,y,4096))))
def hp(x,y,p,d):return he(d,lambda s,dd:he(dd,lambda t,ddd:And(hs(x,s,ddd),And(hb(x,y,t,ddd),hb(s,t,p,ddd)))))
def happ(row,x,y,d):return he(d,lambda p,dd:And(R(row,p),hp(x,y,p,dd)))
def hw(row,s,d):return ha(d,lambda p,dd:ha(dd,lambda x,ddd:ha(ddd,lambda y,dddd:I(And(R(row,p),hp(x,y,p,dddd)),And(R(s,x),R(s,y))))))



def hf(row,out,param,second,d):return ha(d,lambda x,dd:ha(dd,lambda y,ddd:Iff(happ(out,x,y,ddd),And(happ(row,x,y,ddd),And(happ(param,x,y,ddd),happ(second,x,y,ddd))))))
expectednew=ha(9,lambda a,d:ha(d,lambda sa,dd:I(hw(a,sa,dd),ha(dd,lambda b,ddd:ha(ddd,lambda sb,dddd:I(hw(b,sb,dddd),he(dddd,lambda out,d5:he(d5,lambda so,d6:And(hw(out,so,d6),hf(26,out,a,b,d6))))))))))
assert B==expectednew
assert import_(O,6585)==App(12,6,7)and import_(O,6678)==App(3,6,7)
assert import_(X,11679)==happ(28,34,35,17)and import_(X,11688)==happ(30,34,35,17)
assert import_(L,L['definitions']['ActualGamma3'])==B and import_(L,L['definitions']['OriginalOldGamma3At26'])==A and import_(L,L['definitions']['AllOuterMemberAlignedOldGamma3'])==middle
# Three Well guards retain the original old internal member binders.
j=middle
for v in(28,29):_,j=ad(j,v)
wpa,j=im(j)
for v in(30,31):_,j=ad(j,v)
wpb,j=im(j);_,j=both(ex(j,32));_,j=both(ex(j,33));wo,fil=both(j)
assert (wpa,wpb,wo)==(Well(28,29),Well(30,31),Well(32,33))and fil==MemberAlignedFilter(26,32,28,30)
assert all(6 in labs(w)and 7 in labs(w)for w in(wpa,wpb,wo))
assert ts[fil][0]=='Q'and ts[ts[fil][1]]==('NUM',34)
outer=parents['outer'];assert outer['templates'][:97]==P['templates']and outer['terms'][:len(P['terms'])]==P['terms']and len(outer['templates'])==98
assert outer['parent_certificate_sha256']==BP and outer['source_witness_sha256']==WP and outer['full_x0_sha256']==XP
assert outer['source_Gamma3_terms']==[6756,11767]and outer['actual_PS_P0']==[12236,12230]
assert import_(outer,outer['definitions']['OriginalOldGamma3At26'])==A and import_(outer,outer['definitions']['OuterAlignedOldGamma3'])==middle
sc=outer['templates'][-1];assert sc['name']=='outerAlignedOldUPGamma3ToOriginalOldGamma3'and import_(outer,sc['output'])==I(middle,A)
assert not sc['parameters']and not sc['guards']and len(sc['proof'])==16987 and len(sc['disequalities'])==220
for u,v in sc['disequalities']:assert outer['terms'][u][0]==outer['terms'][v][0]=='NUM'and outer['terms'][u][1]!=outer['terms'][v][1]
# Every finite parent is fully replayed with the strict reader, without R00 alias.
rp=M/'check-native-library-q218.py';assert hashlib.sha256(rp.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];verified={};parent_summary={}
for key,c in parents.items():
 assert time.monotonic()-start<25;done,sizes,depths,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0);verified[key]=done;parent_summary[key]={'templates':len(done),'native_rows':sum(len(s['proof'])for s in c['templates'])}
# Prove the operation interfaces are the intended variance, rather than trusting names.
ops=parents['ops'];sc=verified['ops']['gamma0ImplicationCongruence'];assert len(sc['parameters'])==4 and not sc['guards']and not sc['disequalities']
a,aa,b,bb=[R(n,40)for n in range(41,45)]
assert import_(ops,sc['output'],zip(sc['parameters'],[a,aa,b,bb]))==I(I(aa,a),I(I(b,bb),I(I(a,b),I(aa,bb))))
identity=verified['ops']['gamma0Identity'];assert import_(ops,identity['output'],zip(identity['parameters'],[a]))==I(a,a)

def check_link(c):
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()}and c['actual_PS_P0_Gamma3']==[12236,12230,11767]and c['old_P_P0_Gamma3']==[7436,7385,6756]
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(j):assert type(j)is int and 0<=j<len(seen);return seen[j]
 assert set(c['definitions'])=={'ActualGamma3','AllOuterMemberAlignedOldGamma3','OriginalOldGamma3At26'}
 assert loc(c['definitions']['ActualGamma3'])==B and loc(c['definitions']['OriginalOldGamma3At26'])==A and loc(c['definitions']['AllOuterMemberAlignedOldGamma3'])==middle
 out=[];calls=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   key=r['parent'];sc=verified[key][r['export']];args=[loc(v)for v in r['args']];assert len(args)==len(sc['parameters'])and not sc['guards'];binding=list(zip(sc['parameters'],args))
   for u,v in sc['disequalities']:
    uu,vv=ts[import_(parents[key],u,binding)],ts[import_(parents[key],v,binding)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   expected=import_(parents[key],sc['output'],binding);calls.append((key,r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;ante,expected=im(out[a]);assert ante==out[b]
  else:
   assert r['rule']=='GEN';v,p=r['args'];assert type(p)is int and 0<=p<j;v=loc(v);assert ts[v][0]=='NUM';expected=mk('Q',v,out[p]);gens.append((j,ts[v][1],p))
  assert loc(r['formula'])==expected;out.append(expected)
 assert len(out)==162 and c['endpoint']==161 and out[-1]==loc(c['output'])==I(B,A)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
for key,name in [('outer','outerAlignedOldUPGamma3ToOriginalOldGamma3'),('well_param','oldWell28Support29ToActual10037'),('well_output','actual11618ToOldWell32Support33'),('well_second','oldWell30Support31ToActual10861')]:assert any(k==key and n==name for k,n,a in calls)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={26,28,30,32}
# Source-level counterexample to blanket6/7 relabeling inside old Well.
@lru_cache(None)
def blanket(j):
 t=ts[j]
 if t[0]=='NUM':return j
 if t[0]=='R':return R(*({6:32,7:33}.get(ts[v][1],ts[v][1])for v in t[1:]))
 if t[0]=='I':return I(blanket(t[1]),blanket(t[2]))
 return Q({6:32,7:33}.get(ts[t[1]][1],ts[t[1]][1]),blanket(t[2]))
assert blanket(Well(32,33))!=Well(32,33)and blanket(middle)!=middle
negative=[]
for mode in('wrong_pin','wrong_clause','reverse','HYP','selfimport','selfMP','GEN_forward','GEN_wrong','wrong_Well','wrong_App_row','shallow_clause','blanket_members','wrong_inner_AND','forbidden_App5','forbidden_App36'):
 c=copy.deepcopy(L)
 if mode=='wrong_pin':c['parent_pins']['outer']='0'*64
 elif mode=='wrong_clause':c['actual_PS_P0_Gamma3'][2]=11934
 elif mode=='reverse':c['output']=c['definitions']['ActualGamma3']
 elif mode=='HYP':c['proof'][0]['rule']='HYP'
 elif mode=='selfimport':c['proof'][0]['parent']='self'
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='GEN_wrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',26])
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['parent']='well_output'
 elif mode=='wrong_App_row':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',28])
 elif mode=='shallow_clause':c['actual_PS_P0_Gamma3']=[11490,11484,11148]
 elif mode=='blanket_members':c['definitions']['AllOuterMemberAlignedOldGamma3']=c['definitions']['OriginalOldGamma3At26']
 elif mode=='wrong_inner_AND':c['actual_PS_P0_Gamma3'][2]=11727
 else:
  n=5 if mode=='forbidden_App5'else 36
  if ['NUM',n] not in c['terms']:c['terms'].append(['NUM',n])
  next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=c['terms'].index(['NUM',n])
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted link corruption',mode))
for key in('outer',):
 for mode in('HYP','missing_guard','selfMP'):
  assert time.monotonic()-start<25;c=copy.deepcopy(parents[key]);sc=c['templates'][-1]
  if mode=='HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='missing_guard':sc['disequalities'].pop(len(sc['disequalities'])//2)
  else:j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  try:replay(c)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+'_'+mode)
  else:raise AssertionError(('accepted native corruption',key,mode))
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEEP_REVERSE_U_PS_GAMMA3_PASS','certificate_sha256':LP,'parent_pins':{k:h for k,(p,h)in spec.items()},'parent_replays':parent_summary,'actual_PS_P0_Gamma3':[12236,12230,11767],'old_P_P0_Gamma3':[7436,7385,6756],'whole_capture_safe_input_matched':True,'source_parameter_Apps':[[6585,11679],[6678,11688]],'free_labels':[1,26],'filter_only_member_change':True,'old_Well_bound6_7_preserved':True,'rows':len(L['proof']),'CALL_count':len(calls),'GEN_rows_binders_dependencies':gens,'negative_controls':negative,'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact deeper reverse PS Gamma3 plus its new outer/member child. No whole P0/P/U, forwardPT, X0 or kernel/resource theorem.'}
with(H/'deep-reverse-u-ps-gamma3-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
