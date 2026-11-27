"""Independent exact-source and native audit of canonical-U input Well."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='1c9861026fb101409b8c9e9c2e54283ffed4b1f58f870a4d0eb561307d0ae067';UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'
def load(path,pin):
 raw=path.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-canonical-u-input-well-certificate.json',CP);U=load(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json',UP);X=load(H/'x0-full-definition-block-v1.json',XP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP);D=load(E/'native-canonical-u-four-domain-arrows-certificate.json',DP)
def ops(c):
 tt=c['terms'];f=next(j for j,t in enumerate(tt)if t==['NUM',1])
 def imp(j):assert tt[j][0]=='I';return tt[j][1:]
 def both(j):a,z=imp(j);assert z==f;a,b=imp(a);b,z=imp(b);assert z==f;return a,b
 def ad(j,n):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',n];return imp(tt[j][2])
 def ex(j,n):q,z=imp(j);assert z==f and tt[q][0]=='Q'and tt[tt[q][1]]==['NUM',n];a,z=imp(tt[q][2]);assert z==f;return a
 return imp,both,ad,ex
xi,xb,xa,xe=ops(X);ui,ub,ua,ue=ops(U)
j=X['roots']['X0Composition_X17']
for n in (19,20,21,22,23,24,25,26):
 _,j=xa(j,n)
 if n in (20,22,24,26):
  for _ in range(4 if n in (20,22)else 3):_,j=xi(j)
_,j=xi(j);_,j=xb(xe(j,27));_,j=xb(xe(j,28));_,j=xb(j);_,j=xb(j);canonicalU,_=xb(j);assert canonicalU==9325
intermediateU=U['definitions']['OutputWholeU']
def fields(c,j):
 im,bo,ad,ex=ops(c);dr,j=ad(j,29);ds,j=ad(j,30);ws,j=im(j);ps,j=im(j);dt,j=bo(ex(j,31));du,j=bo(ex(j,32));wt,j=bo(j);pt,union=bo(j);return[dr,ds,ws,ps,dt,du,wt,pt,union]
new=fields(X,canonicalU);old=fields(U,intermediateU);assert new==[723,728,3209,8084,1006,1011,4246,9292,9301]
# Independent shared structural pool; no producer builder is executed.
ts=[];index={}
def mk(t):
 if t not in index:assert len(ts)<50000;index[t]=len(ts);ts.append(t)
 return index[t]
def importer(c):
 @lru_cache(None)
 def go(j):
  t=c['terms'][j]
  return mk(tuple(t))if t[0]in('NUM','VAR')else mk((t[0],go(t[1]),go(t[2])))
 return go
ix=importer(X);iu=importer(U);idom=importer(D)
A=ix(new[2]);B=iu(old[2]);assert A!=B and [iu(v)for v in old]==[idom(v)for v in D['definitions']['old_fields']]
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[k][1]for k in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
assert fv(A)==fv(B)=={1,29,30}
dbpool={}
def dm(t):
 if t not in dbpool:dbpool[t]=len(dbpool)
 return dbpool[t]
@lru_cache(None)
def db(j,scope):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return dm(('F',))
 if t[0]=='I':return dm(('I',db(t[1],scope),db(t[2],scope)))
 if t[0]=='Q':return dm(('Q',db(t[2],(ts[t[1]][1],)+scope)))
 assert t[0]=='R'
 def label(k):
  n=ts[k][1];return ('bound',scope.index(n))if n in scope else('free',n)
 return dm(('R',label(t[1]),label(t[2])))
assert db(A,())==db(B,())
p=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(p.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
ROOT='canonicalC1InputWellToIntermediateUInputWell';expected=mk(('I',A,B))
def check(c):
 assert time.monotonic()-START<25
 assert c['format']=='native-canonical-u-input-well-v1'and c['parent_certificate_sha256']==PP and c['source_U_pin']==UP and c['field_intake_pin']==DP and c['canonical_X0_pin']==XP
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert len({tuple(t)for t in c['terms']})==len(c['terms'])
 im=importer(c);d=c['definitions'];assert set(d)=={'CanonicalInputWell3209','IntermediateInputWell','IntermediateWholeU','CanonicalC1U9325'}
 assert im(d['CanonicalInputWell3209'])==A and im(d['IntermediateInputWell'])==B
 assert im(d['IntermediateWholeU'])==iu(intermediateU)and im(d['CanonicalC1U9325'])==ix(canonicalU)
 r=c['templates'][-1];assert r['name']==ROOT and c['roots']==[ROOT]and im(r['output'])==expected and not r['parameters']and not r['guards']
 assert len(r['proof'])==7967 and len(r['disequalities'])==87
 for a,b in r['disequalities']:
  a,b=c['terms'][a],c['terms'][b];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 assert all(q['rule']not in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for q in r['proof'])
 done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0)
 return{'templates':len(done),'rows':len(r['proof']),'guards':len(r['disequalities']),'terms':len(c['terms']),'tree_nodes':sz[ROOT],'tree_depth':dp[ROOT]}
result=check(C);negative=[]
def reject(name,edit,native=False):
 bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
for key in('CanonicalInputWell3209','IntermediateInputWell'):
 other='IntermediateInputWell'if key=='CanonicalInputWell3209'else'CanonicalInputWell3209'
 reject('replace '+key,lambda c,key=key,other=other:c['definitions'].__setitem__(key,c['definitions'][other]))
reject('full U substituted for field',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CanonicalC1U9325']))
reject('source U replaced',lambda c:c.__setitem__('source_U_pin','0'*64))
reject('unreviewed primitive substitution',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
reject('open assumption',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
reject('inherited parent changed',lambda c:c['templates'][0].__setitem__('output',0))
cpool={tuple(t):i for i,t in enumerate(C['terms'])}
def badmp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('self MP',badmp)
def badgen(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=cpool['NUM',29]
reject('GEN captures free row29',badgen)
def badalpha(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and'Alpha'in r['args'][0])['args'][1][0]=cpool['NUM',30]
reject('wrong Alpha binder',badalpha)
for n in(29,30):reject('free coordinate collision '+str(n),lambda c,n=n:c['terms'].__setitem__(cpool['NUM',n],['NUM',1]))
for i in(0,1,7,14,21,28,35,42,49,56,63,70,77,85,86):reject('required literal guard removed '+str(i),lambda c,i=i:c['templates'][-1]['disequalities'].pop(i),True)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_U_INPUT_WELL_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_pins':{'canonical':XP,'intermediate':UP,'field_packet':DP,'native_parent97':PP,'strict_native_reader':RP},'source':{'canonical_U_id':canonicalU,'canonical_Well_id':new[2],'intermediate_U_id':intermediateU,'intermediate_Well_id':old[2],'free_labels':[1,29,30],'direction':'canonical input Well -> intermediate input Well','binding_profile_nodes':len(dbpool)},'native':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only the exact contravariant input-Well field. Source carrier and all98 native templates replayed. No whole U/C1/X0 or kernel completion claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*2**20
out=H/'canonical-u-input-well-independent-check.json';assert not out.exists();out.write_bytes(raw);print(raw.decode())
