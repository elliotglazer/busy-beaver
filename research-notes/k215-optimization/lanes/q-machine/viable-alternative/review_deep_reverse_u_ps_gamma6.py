"""Independent exact-scope review of deep reverse U-input PS Gamma6."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';start=time.monotonic()
LP='4ab04b8278f316793b5ab1de39ba03677b56dadd678efa537e66ec5a2f20bdd7';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
spec={'outer':(M/'native-u-ps-gamma6-outer-certificate.json','0795123429890d00f75b5138773d743d79180565f340ea4cb828c7a8264f870b'),'diagonal':(M/'native-u-ps-gamma6-diagonal-app-certificate.json','312bf308974f4c9aafe0fce07761d512b782d5e46a022d537b49bd053a298d6d'),'well_output':(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),'well_param':(E/'native-c2-gamma0-output-well-certificate.json','ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963'),'app':(E/'native-c2-gamma2-shared-app-certificate.json','ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'),'domains':(H/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(M/'native-u-ps-gamma6-reverse-linked-certificate.json',LP);X=load(K/'x0-full-definition-block-v1.json',XP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',WP);P=load(K/'native-neighborhood-probe-change-certificate.json',BP);parents={k:load(p,pin)for k,(p,pin)in spec.items()}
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
B=nthconj(newp0,6);assert B==import_(X,11894)
j=import_(O,18676)
for v in(40,41):_,j=ad(j,v)
_,j=im(j);ps,_=im(j);assert ps==import_(O,7436)
for v in(17,20):_,ps=ad(ps,v)
_,ps=im(ps);_,oldp0=im(ps);assert oldp0==import_(O,7385)
oldgamma=nthconj(oldp0,6);assert oldgamma==import_(O,6941)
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
common=safe(oldp0,17,26);A=nthconj(common,6);assert A==safe(oldgamma,17,26)and fv(A)==fv(B)=={1,26}
assert A==rename_free(oldgamma,17,26)
D=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(D(x),a));ExD=lambda x,a:Ex(x,And(D(x),a))
def Nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def Sing(x,s):return All(10,Iff(R(s,10),Nb(10,x)))
def Double(x,y,s):return All(10,Iff(R(s,10),Or(Nb(10,x),Nb(10,y))))
def Pair(x,y,p):return ExD(8,ExD(9,And(Sing(x,8),And(Double(x,y,9),Double(8,9,p)))))
def App(row,x,y):return ExD(5,And(R(row,5),Pair(x,y,5)))
def Well(row,s):return All(5,All(6,All(7,I(And(R(row,5),Pair(6,7,5)),And(R(s,6),R(s,7))))))



def Filter(row,out,param):return All(6,All(7,Iff(App(out,6,7),And(App(row,6,7),App(param,6,6)))))
def MemberAlignedFilter(row,out,param):return All(32,All(33,Iff(App(out,32,33),And(App(row,32,33),App(param,32,32)))))
assert A==All(12,All(21,I(Well(12,21),ExD(22,ExD(23,And(Well(22,23),Filter(26,22,12)))))))
# Explicitly rebuild only the Filter with new members. Old Well still binds6/7.
middle=All(28,All(29,I(Well(28,29),ExD(30,ExD(31,And(Well(30,31),MemberAlignedFilter(26,30,28)))))))
def hd(x,d):q=19+d;return Q(q,I(R(1,q),R(x,q)))
def ha(d,fn):v=19+d;return Q(v,I(hd(v,d+1),fn(v,d+1)))
def he(d,fn):v=19+d;return Ex(v,And(hd(v,d+1),fn(v,d+1)))
def hs(x,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Nb(k,x,4096)))
def hb(x,y,s,d):return ha(d,lambda k,dd:Iff(R(s,k),Or(Nb(k,x,4096),Nb(k,y,4096))))
def hp(x,y,p,d):return he(d,lambda s,dd:he(dd,lambda t,ddd:And(hs(x,s,ddd),And(hb(x,y,t,ddd),hb(s,t,p,ddd)))))
def happ(row,x,y,d):return he(d,lambda p,dd:And(R(row,p),hp(x,y,p,dd)))
def hw(row,s,d):return ha(d,lambda p,dd:ha(dd,lambda x,ddd:ha(ddd,lambda y,dddd:I(And(R(row,p),hp(x,y,p,dddd)),And(R(s,x),R(s,y))))))



def hf(row,out,param,d):return ha(d,lambda x,dd:ha(dd,lambda y,ddd:Iff(happ(out,x,y,ddd),And(happ(row,x,y,ddd),happ(param,x,x,ddd)))))
expectednew=ha(9,lambda p,d:ha(d,lambda s,dd:I(hw(p,s,dd),he(dd,lambda out,ddd:he(ddd,lambda os,dddd:And(hw(out,os,dddd),hf(26,out,p,dddd)))))))
assert B==expectednew
assert import_(O,6909)==App(12,6,6)and import_(X,11862)==happ(28,32,32,15)
assert fv(happ(28,32,32,15))=={1,28,32}
assert import_(L,L['definitions']['ActualGamma6'])==B and import_(L,L['definitions']['OriginalOldGamma6At26'])==A and import_(L,L['definitions']['AllOuterMemberAlignedOldGamma6'])==middle
# Parse the middle again and isolate the Well/Filter difference for source evidence.
j=middle
for v in(28,29):_,j=ad(j,v)
wp,j=im(j);_,j=both(ex(j,30));_,j=both(ex(j,31));wo,fil=both(j)
assert wp==Well(28,29)and wo==Well(30,31)and fil==MemberAlignedFilter(26,30,28)
assert 6 in labs(wp)and 7 in labs(wp)and 6 in labs(wo)and 7 in labs(wo)
assert ts[fil][0]=='Q'and ts[ts[fil][1]]==('NUM',32)
# All three new children keep the accepted finite parent literally.
for key,num in(('outer',98),('diagonal',99),('well_output',98)):
 c=parents[key];assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==num
 assert c['parent_certificate_sha256']==BP and c['source_witness_sha256']==WP and c['full_x0_sha256']==XP
 for sc in c['templates'][97:]:
  assert not sc['parameters']and not sc['guards']
  for u,v in sc['disequalities']:assert c['terms'][u][0]==c['terms'][v][0]=='NUM'and c['terms'][u][1]!=c['terms'][v][1]
outer=parents['outer'];sc=outer['templates'][-1];assert sc['name']=='alignedMemberOuterOldUPGamma6ToOriginalOldGamma6'and import_(outer,sc['output'])==I(middle,A)
assert outer['outer_binder_map']=={'12':28,'21':29,'22':30,'23':31}and outer['filter_only_member_map']=={'6':32,'7':33}
assert len(sc['proof'])==12540 and len(sc['disequalities'])==147
w=parents['well_output'];sc=w['templates'][-1];assert sc['name']=='actual10861ToOldWell30Support31'and import_(w,sc['output'])==I(hw(30,31,13),Well(30,31))and import_(X,10861)==hw(30,31,13)
assert len(sc['proof'])==8777 and len(sc['disequalities'])==118
diag=parents['diagonal'];assert diag['source_diagonal_App_terms']==[6909,11862]and diag['formula_only_old_role_alignment']==[[12,28],[6,32]]
oldapp,newapp=App(28,32,32),happ(28,32,32,15)
assert import_(diag,diag['definitions']['OldDiagonalApp28_32_32'])==oldapp and import_(diag,diag['definitions']['ActualDiagonalApp28_32_32'])==newapp
for sc,goal,rows,guards in zip(diag['templates'][97:],(I(oldapp,newapp),I(newapp,oldapp)),(5655,5636),(71,67)):
 assert import_(diag,sc['output'])==goal and len(sc['proof'])==rows and len(sc['disequalities'])==guards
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
 assert c['parent_pins']=={k:h for k,(p,h)in spec.items()}and c['actual_PS_P0_Gamma6']==[12236,12230,11894]and c['old_P_P0_Gamma6']==[7436,7385,6941]
 seen=[];unique=set()
 for j,t in enumerate(c['terms']):
  assert tuple(t)not in unique;unique.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;seen.append(mk(*t))
  else:assert t[0]in('R','E','I','Q')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:]);seen.append(mk(t[0],seen[t[1]],seen[t[2]]))
 def loc(j):assert type(j)is int and 0<=j<len(seen);return seen[j]
 assert set(c['definitions'])=={'ActualGamma6','AllOuterMemberAlignedOldGamma6','OriginalOldGamma6At26'}
 assert loc(c['definitions']['ActualGamma6'])==B and loc(c['definitions']['OriginalOldGamma6At26'])==A and loc(c['definitions']['AllOuterMemberAlignedOldGamma6'])==middle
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
 assert len(out)==124 and c['endpoint']==123 and out[-1]==loc(c['output'])==I(B,A)
 return calls,gens
calls,gens=check_link(L);assert set(k for k,n,a in calls)==set(spec)
for key,name in [('outer','alignedMemberOuterOldUPGamma6ToOriginalOldGamma6'),('well_param','oldWell28Support29ToActual10037'),('well_output','actual10861ToOldWell30Support31'),('diagonal','uPSGamma6DiagonalAppOldToActual'),('diagonal','uPSGamma6DiagonalAppActualToOld')]:assert any(k==key and n==name for k,n,a in calls)
assert {ts[a[0]][1]for k,n,a in calls if k=='app'}=={26,30}
# Source-level counterexample to blanket6/7 relabeling inside old Well.
@lru_cache(None)
def blanket(j):
 t=ts[j]
 if t[0]=='NUM':return j
 if t[0]=='R':return R(*({6:32,7:33}.get(ts[v][1],ts[v][1])for v in t[1:]))
 if t[0]=='I':return I(blanket(t[1]),blanket(t[2]))
 return Q({6:32,7:33}.get(ts[t[1]][1],ts[t[1]][1]),blanket(t[2]))
assert blanket(Well(30,31))!=Well(30,31)and blanket(middle)!=middle
negative=[]
for mode in('wrong_pin','wrong_clause','reverse','HYP','selfimport','selfMP','GEN_forward','GEN_wrong','wrong_diagonal','wrong_Well','wrong_App_row','shallow_clause','blanket_members'):
 c=copy.deepcopy(L)
 if mode=='wrong_pin':c['parent_pins']['diagonal']='0'*64
 elif mode=='wrong_clause':c['actual_PS_P0_Gamma6'][2]=11934
 elif mode=='reverse':c['output']=c['definitions']['ActualGamma6']
 elif mode=='HYP':c['proof'][0]['rule']='HYP'
 elif mode=='selfimport':c['proof'][0]['parent']='self'
 elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='GEN_wrong':next(r for r in c['proof']if r['rule']=='GEN')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',26])
 elif mode=='wrong_diagonal':
  r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='diagonal');r['export']='uPSGamma6DiagonalAppActualToOld'if r['export']=='uPSGamma6DiagonalAppOldToActual'else'uPSGamma6DiagonalAppOldToActual'
 elif mode=='wrong_Well':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='well_param')['parent']='well_output'
 elif mode=='wrong_App_row':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='app')['args'][0]=next(i for i,t in enumerate(c['terms'])if t==['NUM',28])
 elif mode=='shallow_clause':c['actual_PS_P0_Gamma6']=[11490,11484,11148]
 else:c['definitions']['AllOuterMemberAlignedOldGamma6']=c['definitions']['OriginalOldGamma6At26']
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
 else:raise AssertionError(('accepted link corruption',mode))
for key in('outer','diagonal','well_output'):
 for mode in('HYP','missing_guard','selfMP'):
  assert time.monotonic()-start<25;c=copy.deepcopy(parents[key]);sc=c['templates'][-1]
  if mode=='HYP':sc['proof'][0]['rule']='HYP'
  elif mode=='missing_guard':sc['disequalities'].pop(len(sc['disequalities'])//2)
  else:j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
  try:replay(c)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+'_'+mode)
  else:raise AssertionError(('accepted native corruption',key,mode))
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_DEEP_REVERSE_U_PS_GAMMA6_PASS','certificate_sha256':LP,'parent_pins':{k:h for k,(p,h)in spec.items()},'parent_replays':parent_summary,'actual_PS_P0_Gamma6':[12236,12230,11894],'old_P_P0_Gamma6':[7436,7385,6941],'whole_capture_safe_input_matched':True,'source_diagonal':[6909,11862],'free_labels':[1,26],'filter_only_member_change':True,'old_Well_bound6_7_preserved':True,'rows':len(L['proof']),'CALL_count':len(calls),'GEN_rows_binders_dependencies':gens,'negative_controls':negative,'seconds':time.monotonic()-start,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact deeper reverse PS Gamma6 plus three new finite children. No whole P0/P/U, forwardPT, X0 or kernel/resource theorem.'}
with(H/'deep-reverse-u-ps-gamma6-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
