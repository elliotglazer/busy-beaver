"""Independent exact deep reverse-PS Gamma8 review. Shared DAGs only."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,deque
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus';QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
def load(p,pin):
 b=p.read_bytes();assert len(b)<=3*1048576 and hashlib.sha256(b).hexdigest()==pin;return json.loads(b)
PIN='0b49eb3b731022af44ac2b01a84fb1fc2350aa05d27b0258fcc5ec74cf1071a0'
L=load(M/'native-u-ps-gamma8-reverse-linked-certificate.json',PIN)
O=load(H/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
S=load(H/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
P=load(H/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
files={
'outer':M/'native-u-ps-gamma8-outer-certificate.json','filter':M/'native-u-ps-gamma8-filter-certificate.json',
'app':M/'native-u-ps-gamma8-app-certificate.json','diagonal':M/'native-u-ps-gamma8-diagonal-certificate.json','edge':M/'native-u-ps-gamma8-edge-certificate.json','well_output':M/'native-u-ps-gamma8-well-certificate.json',
'wellA':E/'native-c2-gamma0-output-well-certificate.json','wellB':E/'native-c2-gamma2-output-well-certificate.json','domains':QM/'native-domain-probe-schema-certificate.json','ops':E/'native-gamma0-congruence-operations-certificate.json'}
EXPECTED={'outer':'30603b435dfacb74fbf9b6cf1a417ef717ad89cc361e3f7a3583f62d94228aab','filter':'9088e7604519187e4cfd7c843221dbc5975fcb568bca7c760c6c3327c9189e8f','app':'bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d','diagonal':'32300374437119a7ea33385b1036ba32880ecd21ca64b72933ea2d70e9ba4ca1','edge':'eb0eddaa850532e94926c307aaea0c863b0f45154cb1e880b17307ce1ccdb7e4','well_output':'15f9220440bb25a63bab2848a8e8759202ece59d9c9248b55f3e447ab8ab2788','wellA':'ef43807b65295cf67e65130609649a3f70fb3e06dc7a960292235e5272ff0963','wellB':'6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7','domains':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a'}
assert L['parent_pins']==EXPECTED
C={k:load(p,EXPECTED[k])for k,p in files.items()}
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
T=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(T)<50000;pool[key]=len(T);T.append(key)
 return pool[key]
def num(n):assert type(n)is int and n>=0;return mk('NUM',n)
F=num(1)
def I(a,b):return mk('I',a,b)
def R(a,b):return mk('R',num(a),num(b))
def Q(x,a):return mk('Q',num(x),a)
def N(a):return I(a,F)
def And(a,b):return N(I(a,N(b)))
def Iff(a,b):return And(I(a,b),I(b,a))
def Ex(x,a):return N(Q(x,N(a)))
def importer(c):
 @lru_cache(None)
 def imp(j):
  z=c['terms'][j]
  if z[0]=='NUM':return num(z[1])
  if z[0]=='VAR':return mk(*z)
  assert z[0]in('I','R','Q','E');return mk(z[0],imp(z[1]),imp(z[2]))
 return imp
impO,impS,impL=map(importer,(O,S,L))
imports={k:importer(c)for k,c in C.items()}
def arrow(i):assert T[i][0]=='I';return T[i][1:]
def both(i):
 m,f=arrow(i);assert f==F;a,n=arrow(m);b,f=arrow(n);assert f==F;return a,b
def allD(i,z):
 t=T[i];assert t[:2]==('Q',num(z));return arrow(t[2])
def exD(i,z):
 q,f=arrow(i);assert f==F and T[q][:2]==('Q',num(z));b,f=arrow(T[q][2]);assert f==F;return both(b)
def conj(i,n):
 out=[]
 for _ in range(n-1):a,i=both(i);out.append(a)
 return out+[i]
def path(c,root,target):
 todo=deque([(root,[])]);seen=set()
 while todo:
  j,p=todo.popleft()
  if j==target:return p
  if j in seen:continue
  seen.add(j);t=c['terms'][j]
  if t[0]in('I','R','Q','E'):
   for k in(1,2):todo.append((t[k],p+[k]))
 raise AssertionError(('not reachable',root,target))
# Exact nested source provenance. Root containment is checked independently.
paths={'actual_U':path(S,S['roots']['X0Constant_X17'],13199),'old_U':path(O,O['templates'][-1]['output'],18676)}
j=impS(13199)
for z in(24,25):_,j=allD(j,z)
_,j=arrow(j);ps,_=arrow(j);assert ps==impS(12236)
j=impO(18676)
for z in(40,41):_,j=allD(j,z)
_,j=arrow(j);ops,_=arrow(j);assert ops==impO(7436)
def p0(i,labels):
 for z in labels:_,i=allD(i,z)
 _,i=arrow(i);_,i=arrow(i);return i
assert p0(ps,(26,27))==impS(12230) and p0(ops,(17,20))==impO(7385)
assert conj(impS(12230),11)[8]==impS(12038) and conj(impO(7385),11)[8]==impO(7161)
@lru_cache(None)
def fv(i):
 z=T[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(T[j][1]for j in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{T[z[1]][1]}
@lru_cache(None)
def labs(i):
 z=T[i]
 if z[0]=='NUM':return frozenset()
 if z[0]=='R':return frozenset(T[j][1]for j in z[1:])
 if z[0]=='I':return labs(z[1])|labs(z[2])
 return labs(z[2])|{T[z[1]][1]}
@lru_cache(None)
def sub(i,x,y):
 if x==y or x not in fv(i):return i
 t=T[i]
 if t[0]=='R':return R(*(y if T[j][1]==x else T[j][1]for j in t[1:]))
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=T[t[1]][1];b=t[2]
 if z==x:return i
 if z==y:
  w=max(labs(b)|{x,y})+1;return Q(w,sub(sub(b,z,w),x,y))
 return Q(z,sub(b,x,y))
old=sub(impO(7161),17,26);actual=impS(12038)
assert old==conj(sub(impO(7385),17,26),11)[8] and fv(old)==fv(actual)=={1,26}
def fields(i,labels):
 a,sa,b,sb,t,st,x,y,z=labels
 domains=[]
 for v in(a,sa):d,i=allD(i,v);domains.append(d)
 wa,i=arrow(i)
 for v in(b,sb):d,i=allD(i,v);domains.append(d)
 wb,i=arrow(i)
 for v in(t,st):d,i=exD(i,v);domains.append(d)
 wt,fil=both(i)
 dx,i=allD(fil,x);dy,mat=allD(i,y);domains += [dx,dy]
 forward,reverse=both(mat);at,rhs=arrow(forward);assert arrow(reverse)==(rhs,at)
 ar,tail=both(rhs);nb,inner=both(tail);dz,apps=exD(inner,z);domains.append(dz);aa,bb=both(apps)
 return dict(WellA=wa,WellB=wb,WellT=wt,Filter=fil,Matrix=mat,AppT=at,AppR=ar,Nb=nb,Inner=inner,InnerD=dz,DiagA=aa,EdgeB=bb,domains=domains)
a=fields(old,(12,21,3,14,22,23,6,7,30));b=fields(actual,(28,29,30,31,32,33,34,35,36))
expected={'WellA':10037,'WellB':10861,'WellT':11618,'Filter':12013,'Matrix':12009,'AppT':11661,'AppR':11670,'Nb':11945,'Inner':11998,'InnerD':3089,'DiagA':11954,'EdgeB':11989}
assert all(b[k]==impS(v)for k,v in expected.items())
# Direct old definitions and de Bruijn comparison isolate the diagonal/edge meanings.
def D(v,k=2):return Q(k,I(R(1,k),R(v,k)))
def AD(v,f):return Q(v,I(D(v),f))
def ED(v,f):return Ex(v,And(D(v),f))
def nb(x,y):return And(Q(100,Iff(R(x,100),R(y,100))),Q(100,Iff(R(100,x),R(100,y))))
def sing(x,s):return AD(10,Iff(R(s,10),nb(10,x)))
def dbl(x,y,s):return AD(10,Iff(R(s,10),I(N(nb(10,x)),nb(10,y))))
def app(r,x,y):
 pair=ED(8,ED(9,And(sing(x,8),And(dbl(x,y,9),dbl(8,9,5)))))
 return ED(5,And(R(r,5),pair))
assert a['DiagA']==app(12,30,30) and a['EdgeB']==app(3,30,7)
@lru_cache(None)
def db(i,env=()):
 t=T[i]
 if t[0]=='NUM':return ('F',)
 if t[0]=='R':return ('R',*(('B',env[::-1].index(T[j][1]))if T[j][1]in env else('V',T[j][1])for j in t[1:]))
 if t[0]=='I':return ('I',db(t[1],env),db(t[2],env))
 assert t[0]=='Q';return ('Q',db(t[2],env+(T[t[1]][1],)))
assert db(b['DiagA'])==db(app(28,36,36)) and db(b['EdgeB'])==db(app(30,36,35))
# Independently construct the six paid outer changes and three filter changes.
def rename_binders(i,mapping,counts):
 cache={}
 def go(j):
  if j in cache:return cache[j]
  t=T[j]
  if t[0]in('NUM','R'):v=j
  elif t[0]=='I':v=I(go(t[1]),go(t[2]))
  else:
   assert t[0]=='Q';x=T[t[1]][1];y=mapping.get(x,x);body=t[2]
   if y!=x:
    assert y not in fv(body)-{x};counts[x]+=1;body=sub(body,x,y)
   v=Q(y,go(body))
  cache[j]=v;return v
 return go(i)
counts=Counter();middle=rename_binders(old,{12:28,21:29,3:30,14:31,22:32,23:33},counts)
assert counts==Counter({x:1 for x in(12,21,3,14,22,23)})
m=fields(middle,(28,29,30,31,32,33,6,7,101));assert fv(m['EdgeB'])=={1,30,101,7}
counts2=Counter();partial=rename_binders(m['Filter'],{6:34,7:35,101:36},counts2);assert counts2==Counter({6:1,7:1,101:1})
def replace(i,needle,value):
 @lru_cache(None)
 def go(j):
  if j==needle:return value
  z=T[j]
  if z[0]in('NUM','R'):return j
  if z[0]=='I':return I(go(z[1]),go(z[2]))
  return mk('Q',z[1],go(z[2]))
 return go(i)
mm=fields(replace(middle,m['Filter'],partial),(28,29,30,31,32,33,34,35,36))
assert all(mm[k]==m[k]for k in('WellA','WellB','WellT'))
expecteddefs={'ActualGamma8':actual,'OuterAlignedOldGamma8':middle,'OriginalOldGamma8At26':old,'OuterAlignedOldGamma8Filter':m['Filter'],'MembersInnerAlignedOldGamma8Filter':partial,'ActualGamma8Filter':b['Filter']}
assert {k:impL(v)for k,v in L['definitions'].items()}==expecteddefs
P95=load(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36')
verified={};stats={}
for alias,c in C.items():
 assert time.monotonic()-START<25
 prefix=P95 if alias=='domains'else P;pn=len(prefix['templates'])
 assert c['templates'][:pn]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
 assert not any(r['rule']in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for s in c['templates']for r in s['proof'])
 verified[alias],sz,dp,ct=replay(c)
 stats[alias]={'templates':len(c['templates']),'rows':sum(len(z['proof'])for z in c['templates'][pn:]),'new_guards':[len(z['disequalities'])for z in c['templates'][pn:]]}
 for s in c['templates'][pn:]:
  assert not s['guards']
  for x,y in s['disequalities']:
   tx,ty=c['terms'][x],c['terms'][y]
   if tx[0]==ty[0]=='NUM':assert type(tx[1])is int and type(ty[1])is int and tx[1]!=ty[1]
# Instantiate only existing parameter slots, never object-variable substitution.
def native(alias,name,args):
 c=C[alias];sc=verified[alias][name];assert len(args)==len(sc['parameters']) and not sc['guards'];bind=dict(zip(sc['parameters'],args))
 @lru_cache(None)
 def inst(j):
  if j in bind:return bind[j]
  t=c['terms'][j]
  if t[0]=='NUM':return num(t[1])
  assert t[0]in('I','R','Q','E');return mk(t[0],inst(t[1]),inst(t[2]))
 for x,y in sc['disequalities']:
  a1,b1=T[inst(x)],T[inst(y)];assert a1[0]==b1[0]=='NUM' and a1[1]!=b1[1]
 return inst(sc['output'])
assert native('outer',C['outer']['roots'][0],[])==I(middle,old)
assert native('filter',C['filter']['roots'][0],[])==I(partial,m['Filter'])
for alias,rows in [('app',[(26,'AppR'),(32,'AppT')]),('diagonal',[(28,'DiagA')]),('edge',[(30,'EdgeB')])]:
 for row,key in rows:
  n0,n1=C[alias]['roots'];assert native(alias,n0,[num(row)])==I(mm[key],b[key]) and native(alias,n1,[num(row)])==I(b[key],mm[key])
 for sc in C[alias]['templates'][97:]:
  param=sc['parameters'][0];gs=[]
  for x,y in sc['disequalities']:
   if param in(x,y):gs.append(C[alias]['terms'][y if x==param else x][1])
  assert sorted(gs)==[5,36 if alias=='app'else 37]
assert native('wellA',C['wellA']['roots'][0],[])==I(m['WellA'],b['WellA'])
assert native('wellB',C['wellB']['roots'][0],[])==I(m['WellB'],b['WellB'])
assert native('well_output',C['well_output']['roots'][0],[])==I(b['WellT'],m['WellT'])
# Parent reconstruction claims are checked row by row separately from replay.
SRCAPP=load(E/'native-c2-gamma0-shared-app-certificate.json','6a324cff301d9f8e5b3b0fcfba56d18e441a19b0521fe3ed9bed68c601d7c1ba')
SRCWELL=load(M/'native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b')
rebuild_rows=0
for alias in('app','diagonal','edge','well_output'):
 src=SRCWELL if alias=='well_output'else SRCAPP;c=C[alias]
 if alias=='well_output':perm={n:n+2 for n in range(30,49)}|{49:30,50:31}
 else:
  a1,b1,k=(34,35,36)if alias=='app'else((36,36,37)if alias=='diagonal'else(36,35,37));perm={30:a1,31:b1,32:k,33:k+1,34:k+2,35:k+3,36:k+4}
 assert c['reconstruction_map']=={str(k):v for k,v in perm.items()}
 names=['actual10861ToOldWell30Support31']if alias=='well_output'else['gamma0AppRowToCanonical','gamma0CanonicalAppToRow']
 source_new=[next(z for z in src['templates']if z['name']==name)for name in names];dest_new=c['templates'][97:];assert len(source_new)==len(dest_new)
 for sc,dc in zip(source_new,dest_new):
  sm=dict(zip(sc['parameters'],dc['parameters']));impD=imports[alias]
  @lru_cache(None)
  def tr(j):
   if j in sm:return impD(sm[j])
   t=src['terms'][j]
   if t[0]=='NUM':return num(perm.get(t[1],t[1]))
   assert t[0]in('I','R','Q','E');return mk(t[0],tr(t[1]),tr(t[2]))
  assert tr(sc['output'])==impD(dc['output']) and sc['endpoint']==dc['endpoint'] and len(sc['proof'])==len(dc['proof'])
  for key in('guards','disequalities'):assert [[tr(x),tr(y)]for x,y in sc[key]]==[[impD(x),impD(y)]for x,y in dc[key]]
  for sr,dr in zip(sc['proof'],dc['proof']):
   assert sr['rule']==dr['rule'] and tr(sr['formula'])==impD(dr['formula']);rule=sr['rule'];sa,da=sr['args'],dr['args']
   if rule=='MP':assert sa==da
   elif rule=='CALL':assert sa[0]==da[0] and sa[2]==da[2] and [tr(j)for j in sa[1]]==[impD(j)for j in da[1]]
   elif rule=='GEN':assert tr(sa[0])==impD(da[0]) and sa[1]==da[1]
   elif rule=='R8':assert sa[4]==da[4] and [tr(j)for j in sa[:4]]==[impD(j)for j in da[:4]]
   else:assert [tr(j)for j in sa]==[impD(j)for j in da]
   rebuild_rows+=1

def checklink(c):
 assert c['parent_pins']==EXPECTED and c['actual_PS_P0_Gamma8']==[12236,12230,12038] and c['old_P_P0_Gamma8']==[7436,7385,7161]
 ci=importer(c);assert {k:ci(v)for k,v in c['definitions'].items()}==expecteddefs
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=native(r['parent'],r['export'],[ci(i)for i in r['args']])
  elif r['rule']=='MP':
   a1,b1=r['args'];assert type(a1)is type(b1)is int and 0<=a1<j and 0<=b1<j;x,y=arrow(done[a1]);assert x==done[b1];f=y
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j;zt=c['terms'][z];assert zt[0]=='NUM' and type(zt[1])is int;f=Q(zt[1],done[p])
  assert f==ci(r['formula']);done.append(f)
 assert c['endpoint']==len(done)-1 and ci(c['output'])==done[-1]==I(actual,old)
 return Counter(r['rule']for r in c['proof'])
counts=checklink(L)
negative=[]
def rejects(name,fn):
 assert time.monotonic()-START<25
 try:fn()
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted mutation',name))
for mode in('wrong_scope','reverse','bad_def','HYP','SUBST','MPself','GENfuture','GENlabel','wrong_edge','wrong_diagonal','illegal_app','illegal_edge','omit_filter_alpha','wrong_well'):
 c=copy.deepcopy(L)
 if mode=='wrong_scope':c['actual_PS_P0_Gamma8'][2]=12144
 elif mode=='reverse':c['output']=c['definitions']['OriginalOldGamma8At26']
 elif mode=='bad_def':c['definitions']['OriginalOldGamma8At26']=c['definitions']['OuterAlignedOldGamma8']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='MPself':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GENfuture':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode=='GENlabel':r=next(r for r in c['proof']if r['rule']=='GEN');r['args'][0]=next(j for j,t in enumerate(c['terms'])if t==['NUM',26])
 elif mode in('wrong_edge','wrong_diagonal'):
  a1='edge'if mode=='wrong_edge'else'diagonal';r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']==a1);names=C[a1]['roots'];r['export']=names[1]if r['export']==names[0]else names[0]
 elif mode in('illegal_app','illegal_edge'):
  a1='app'if mode=='illegal_app'else'edge';v=36 if a1=='app' else 37;r=next(r for r in c['proof']if r['rule']=='CALL'and r['parent']==a1);r['args'][0]=len(c['terms']);c['terms'].append(['NUM',v])
 elif mode=='omit_filter_alpha':next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='filter')['export']='unpaid'
 else:next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='wellA')['parent']='well_output'
 rejects(mode,lambda:checklink(c))
for alias in('outer','filter','app','diagonal','edge','well_output'):
 c=copy.deepcopy(C[alias]);sc=c['templates'][-1];del sc['disequalities'][len(sc['disequalities'])//2];rejects(alias+' missing guard',lambda:replay(c))
 c=copy.deepcopy(C[alias]);sc=c['templates'][-1];r=next(r for r in sc['proof']if r['rule']=='GEN');r['args'][1]=len(sc['proof']);rejects(alias+' invalid GEN',lambda:replay(c))
# Two source controls reject the tempting unbound-edge/capture replacements.
assert db(b['EdgeB'])!=db(app(30,34,36));negative.append('Gamma9 edge direction differs')
@lru_cache(None)
def unsafe101to30(i):
 z=T[i]
 if z[0]=='NUM':return num(30)if z[1]==101 else i
 return mk(z[0],unsafe101to30(z[1]),unsafe101to30(z[2]))
wrong=replace(middle,m['Inner'],unsafe101to30(m['Inner']));assert wrong!=middle;negative.append('inner capture repair cannot be erased')
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EXACT_DEEP_REVERSE_PS_GAMMA8_PASS','certificate_sha256':PIN,'note_sha256':hashlib.sha256((M/'native-u-ps-gamma8-reverse-linked-proof.txt').read_bytes()).hexdigest(),'parent_pins':EXPECTED,'parents':stats,'paths':paths,'source_ids':{'actual':[13199,12236,12230,12038],'old':[18676,7436,7385,7161]},'source_field_ids':expected,'capture':{'outer3to30':'inner30to101','filter':'6/7/101 to34/35/36'},'link_rows':len(L['proof']),'link_counts':dict(counts),'reconstructed_rows_compared':rebuild_rows,'negative_controls':negative,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact deep reverse PS Gamma8 only. Actual12038 -> whole-capture-safe old7161 at relation26. No full P0/P/U/X0 or kernel claim.'}
out=H/'u-ps-gamma8-reverse-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
