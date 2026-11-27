"""Bounded exact-source/native checks for the C3 same-witness output Well."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='67451a4494f795a7e4205d640131575e8a9e1f8738f5d3bec73ce102285a2fa5';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-c3-output-well-certificate.json',CP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP);X=load(H/'x0-full-definition-block-v1.json',XP);O=load(H/'native-c3-whole-witness-coordinate-certificate.json',WP)
def ops(c):
 ts=c['terms'];f=next(i for i,t in enumerate(ts)if t==['NUM',1])
 def im(j):assert ts[j][0]=='I';return ts[j][1:]
 def bo(j):a,z=im(j);assert z==f;a,nb=im(a);b,z=im(nb);assert z==f;return a,b
 def ad(j,n):assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',n];return im(ts[j][2])
 def ex(j,n):q,z=im(j);assert z==f and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',n];a,z=im(ts[q][2]);assert z==f;return a
 return im,bo,ad,ex
xi,xb,xa,xe=ops(X);oi,ob,oa,oe=ops(O)
j=X['roots']['X0Inverse_X17']
for n in(19,20,21,22):
 _,j=xa(j,n)
 if n in(20,22):
  for _ in range(4 if n==20 else 3):_,j=xi(j)
xbj,xout=xi(j);assert(xbj,xout)==(13761,14002)
nd23,j=xb(xe(xout,23));nd24,j=xb(xe(j,24));nw,_=xb(j)
r=next(s for s in O['templates']if s['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');_,oout=oi(r['output']);od23,j=ob(oe(oout,23));typed,graphs=ob(oe(j,24));od24,j=ob(typed);ow,_=ob(j)
assert(od23,od24,ow,nd23,nd24,nw)==(6544,6548,6563,29,34,851)
source_defs={'OldC3OutputWell6563':(O,ow),'CanonicalC3OutputWell851':(X,nw),'OldDomain23':(O,od23),'OldDomain24':(O,od24),'CanonicalDomain23':(X,nd23),'CanonicalDomain24':(X,nd24)}
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25 and c['source_witness_sha256']==WP and c['full_x0_sha256']==XP and c['parent_certificate_sha256']==PP
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 ts=c['terms'];ix={tuple(t):i for i,t in enumerate(ts)};assert len(ix)==len(ts)
 def put(other,j):
  @lru_cache(None)
  def go(i):
   z=other['terms'][i];return ix[tuple(z)]if z[0]=='NUM'else ix[z[0],go(z[1]),go(z[2])]
  return go(j)
 definitions={k:put(a,b)for k,(a,b)in source_defs.items()};assert c['definitions']==definitions
 a,b=definitions['OldC3OutputWell6563'],definitions['CanonicalC3OutputWell851'];root=c['templates'][-1]
 assert root['name']=='oldC3OutputWell23Support24ToCanonical851'and c['roots']==[root['name']]and root['output']==ix['I',a,b]and not root['parameters']and not root['guards']
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':return frozenset(ts[k][1]for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 assert fv(a)==fv(b)=={1,23,24}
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
  def lab(k):
   n=ts[k][1];return ('bound',scope.index(n))if n in scope else('free',n)
  return dm(('R',lab(t[1]),lab(t[2])))
 assert db(a,())==db(b,())
 assert len(root['proof'])==8722 and len(root['disequalities'])==110
 for u,v in root['disequalities']:assert ts[u][0]==ts[v][0]=='NUM'and ts[u][1]!=ts[v][1]
 assert not any(q['rule']in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for q in root['proof'])
 done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0)
 return{'templates':len(done),'rows':8722,'guards':110,'free_labels':[1,23,24],'binding_nodes':len(dbpool),'tree_nodes':sz[root['name']],'tree_depth':dp[root['name']]}
result=check(C);negative=[]
def reject(name,edit,native=False):
 c=copy.deepcopy(C);edit(c)
 try:replay(c)if native else check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
ix={tuple(t):i for i,t in enumerate(C['terms'])}
for key in source_defs:
 reject('replaced field '+key,lambda c,key=key:c['definitions'].__setitem__(key,ix['NUM',1]))
reject('bare canonical Well',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CanonicalC3OutputWell851']))
reject('wrong witness source',lambda c:c.__setitem__('source_witness_sha256','0'*64))
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
reject('row support collapse',lambda c:c['terms'].__setitem__(ix['NUM',24],['NUM',23]))
def badgen(c):next(q for q in c['templates'][-1]['proof']if q['rule']=='GEN')['args'][0]=ix['NUM',23]
reject('captured graph23 GEN',badgen)
def badmp(c):
 j,q=next((j,q)for j,q in enumerate(c['templates'][-1]['proof'])if q['rule']=='MP');q['args'][0]=j
reject('self MP',badmp)
for j in(0,1,10,20,30,40,50,60,70,80,90,100,108,109):reject('missing guard '+str(j),lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),True)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_OUTPUT_WELL_SOURCE_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'source_fields':{'old':[od23,od24,ow],'canonical':[nd23,nd24,nw]},'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Same graph23/support24 Well only; no P/U/Bij/inverse/C3 closure.'}
out=H/'native-c3-output-well-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
