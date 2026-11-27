"""Independent raw-source review. No producer modules, native replay, or proofs."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,time,copy
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];START=time.monotonic()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inputs={}
def load(path,pin):
 p=W/path;raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 c=json.loads(raw);assert len(c.get('terms',[]))<50000
 inputs[path]={'sha256':pin,'bytes':len(raw),'terms':len(c.get('terms',[]))};return c
def budget():assert time.monotonic()-START<24.5
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/';S='lanes/integration/q-old-side-next-source-intake/'
a=load(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86')
b=load(K+'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
c=load(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
intake=load(S+'source-intake-v3.json','874ba94307ae81c4c294e9873ffbf4b2ea46f65d1c206a4604ec2790a3945890')
saved=load(S+'source-formulas-v3.json','cf6b8eacddc6bdc9f00dc734bf31281aeb9bd4b113b0f21824250e97fbfc8571')
accepted=load('review/q-old-side-output-pt-gamma4-reverse-accepted-20261115.json','492736c6961b6b8e90c65247257b60e1bf881741c0e3fd9281ce1a2d52ffd589')
g4=load(K+'native-old-side-output-pt-gamma4-reverse-certificate.json','c7dabcf3d5f0b3c190b3c19ce77b9785fc97728ebb76f909ca2254e01a112bb7')
t=[];pool={}
def mk(*r):
 if r not in pool:pool[r]=len(t);t.append(r)
 return pool[r]
def reader(doc):
 @lru_cache(None)
 def get(j):
  row=doc['terms'][j]
  if row[0]=='NUM':assert len(row)==2 and type(row[1])is int;return mk(*row)
  assert row[0]in('R','I','Q') and len(row)==3
  return mk(row[0],get(row[1]),get(row[2]))
 return get
ar,br,cr,sr,gr=map(reader,[a,b,c,saved,g4]);N=lambda n:mk('NUM',n);I=lambda x,y:mk('I',x,y);Q=lambda n,x:mk('Q',N(n),x);R=lambda x,y:mk('R',N(x),N(y));F=N(1)
NEG=lambda x:I(x,F);AND=lambda x,y:NEG(I(x,NEG(y)));IFF=lambda x,y:AND(I(x,y),I(y,x));EX=lambda n,x:NEG(Q(n,NEG(x)))
def im(j):assert t[j][0]=='I';return t[j][1:]
def neg(j):x,f=im(j);assert f==F;return x
def both(j):x,y=im(neg(j));return x,neg(y)
def iff(j):x,y=both(j);u,v=im(x);assert im(y)==(v,u);return u,v
def num(j):assert t[j][0]=='NUM';return t[j][1]
def atom(j):assert t[j][0]=='R';return tuple(num(x)for x in t[j][1:])
def q(j):assert t[j][0]=='Q';return num(t[j][1]),t[j][2]
def ex(j):n,b=q(neg(j));return n,neg(b)
def dom(j,n=None):
 probe,b=q(j);x,y=im(b);assert atom(x)==(1,probe);v,z=atom(y);assert z==probe==2 and v!=2
 if n is not None:assert v==n
 return v
def alld(j,n=None):v,b=q(j);d,x=im(b);dom(d,v);assert n is None or v==n;return v,d,x
def exd(j,n=None):v,b=ex(j);d,x=both(b);dom(d,v);assert n is None or v==n;return v,d,x
D=lambda v:Q(2,I(R(1,2),R(v,2)));AD=lambda v,b:Q(v,I(D(v),b));ED=lambda v,b:EX(v,AND(D(v),b))
@lru_cache(None)
def fv(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(atom(j))
 if r[0]=='I':return fv(r[1])|fv(r[2])
 return fv(r[2])-{num(r[1])}
@lru_cache(None)
def labels(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(atom(j))
 if r[0]=='I':return labels(r[1])|labels(r[2])
 return labels(r[2])|{num(r[1])}
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in fv(j):return j
 r=t[j]
 if r[0]=='R':return R(*(y if z==x else z for z in atom(j)))
 if r[0]=='I':return I(sub(r[1],x,y),sub(r[2],x,y))
 n,b=q(j)
 if n==x:return j
 if n==y:
  z=max(labels(b)|{x,y})+1;b=sub(b,n,z);n=z
 return Q(n,sub(b,x,y))
NB=lambda x,y:AND(Q(100,IFF(R(x,100),R(y,100))),Q(100,IFF(R(100,x),R(100,y))))
SING=lambda x,s:AD(10,IFF(R(s,10),NB(10,x)))
DOUBLE=lambda x,y,s:AD(10,IFF(R(s,10),I(NEG(NB(10,x)),NB(10,y))))
PAIR=lambda x,y,p:ED(8,ED(9,AND(SING(x,8),AND(DOUBLE(x,y,9),DOUBLE(8,9,p)))))
APP=lambda row,x,y:ED(5,AND(R(row,5),PAIR(x,y,5)))
WELL=lambda row,support:AD(5,AD(6,AD(7,I(AND(R(row,5),PAIR(6,7,5)),AND(R(support,6),R(support,7))))))
SUBSET=lambda u,v:AD(6,AD(7,I(APP(u,6,7),APP(v,6,7))))
def nb(j):
 x,y=both(j);p,z=q(x);u,v=iff(z);a,k=atom(u);b,l=atom(v);assert p==k==l==100 and j==NB(a,b);return a,b
def app(j):
 p,_,b=exd(j,5);r,pr=both(b);row,k=atom(r);assert k==p
 _,_,pr=exd(pr,8);_,_,pr=exd(pr,9);sng,rest=both(pr);dbl,_=both(rest)
 _,_,sng=alld(sng,10);lhs,rhs=iff(sng);assert atom(lhs)==(8,10);k,x=nb(rhs);assert k==10
 _,_,dbl=alld(dbl,10);lhs,rhs=iff(dbl);assert atom(lhs)==(9,10);_,rhs=im(rhs);k,y=nb(rhs);assert k==10
 assert j==APP(row,x,y);return row,x,y
def well(j):
 _,_,z=alld(j,5);_,_,z=alld(z,6);_,_,z=alld(z,7);ant,con=im(z);r,_=both(ant);row,k=atom(r);assert k==5
 x,y=both(con);support,k=atom(x);assert k==6 and atom(y)==(support,7)and j==WELL(row,support);return row,support
@lru_cache(None)
def formula(j):
 for tag,fn in [('App',app),('Nb',nb),('Well',well)]:
  try:return [tag,*fn(j)]
  except(AssertionError,IndexError,ValueError):pass
 try:return ['D',dom(j)]
 except(AssertionError,IndexError,ValueError):pass
 for tag,fn in [('ForallD',alld),('ExistsD',exd)]:
  try:v,d,z=fn(j);return [tag,v,formula(z)]
  except(AssertionError,IndexError,ValueError):pass
 try:x,y=iff(j);return ['Iff',formula(x),formula(y)]
 except(AssertionError,IndexError,ValueError):pass
 try:x,y=both(j);return ['And',formula(x),formula(y)]
 except(AssertionError,IndexError,ValueError):pass
 try:return ['Not',formula(neg(j))]
 except(AssertionError,IndexError,ValueError):pass
 if t[j][0]=='I':x,y=im(j);return ['Implies',formula(x),formula(y)]
 if t[j][0]=='Q':v,z=q(j);return ['Forall',v,formula(z)]
 if t[j][0]=='R':return ['R',*atom(j)]
 return ['Num',num(j)]
def native_root(doc,get):
 assert len(doc['roots'])==1
 items=[r for r in doc['templates']if r['name']==doc['roots'][0]];assert len(items)==1
 return get(items[0]['output'])
def recover_u(doc,get,n,m):
 _,j=im(native_root(doc,get));v,j=ex(j);assert v==n;_,j=both(j);v,j=ex(j);assert v==m;j,_=both(j)
 for k in range(3):_,j=both(j)
 u,_=both(j);return u
old=recover_u(a,ar,27,28);old2=recover_u(b,br,22,23);assert old==ar(18676)and old2==br(18676)
general,special=im(cr(c['output']));v,h=q(general);assert v==22 and special==sub(h,22,27)
spec,canonical=im(special);assert spec==sub(old2,22,27)==cr(4047)
def fields(j):
 _,d40,j=alld(j,40);_,d41,j=alld(j,41);w,j=im(j);ps,j=im(j);_,d42,j=exd(j,42);_,d43,j=exd(j,43);ow,j=both(j);pt,un=both(j)
 return [d40,d41,w,ps,d42,d43,ow,pt,un]
f1,f2=map(fields,[old,spec]);assert [k for k in range(9)if f1[k]!=f2[k]]==[3,7]
assert f1[7]==ar(7457)and f2[7]==cr(1111)
def pbody(j,support):
 _,_,j=alld(j,17);_,_,j=alld(j,support);w,j=im(j);ss,p0=im(j);assert w==WELL(17,support) and ss==SUBSET(17,42)
 return p0,w,ss
p1,w1,ss1=pbody(f1[7],21);p2,w2,ss2=pbody(f2[7],20);assert p1==ar(7385)and p2==cr(1065)
def clauses(j):
 out=[]
 for k in range(10):a,j=both(j);out.append(a)
 return out+[j]
ca,cb=map(clauses,[p1,p2]);SIDS=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355];TIDS=[297,329,396,436,478,555,621,695,841,924,1035]
assert ca==[ar(i)for i in SIDS]and cb==[cr(i)for i in TIDS]
assert all(fv(j)=={1,17}for j in ca+cb)
assert sr(saved['roots']['C1OldU'])==old and sr(saved['roots']['SpecializedC2OldU'])==spec
assert sr(saved['roots']['C1P0'])==p1 and sr(saved['roots']['SpecializedP0'])==p2
assert sr(saved['roots']['MissingPT'])==I(f1[7],f2[7])and sr(saved['roots']['MissingReverseP0'])==I(p1,p2)
for k in range(11):
 assert sr(saved['roots']['MissingReverseGamma'+str(k)])==I(ca[k],cb[k])
 entry=intake['reverse_clauses'][k];assert entry['index']==k and entry['C1_source']==SIDS[k] and entry['specialized_target']==TIDS[k]and entry['free']==[1,17]
assert native_root(g4,gr)==I(ca[4],cb[4])
assert accepted['certificate']==K+'native-old-side-output-pt-gamma4-reverse-certificate.json'and accepted['certificate_sha256']==inputs[accepted['certificate']]['sha256']and accepted['status']=='ACCEPTED_INDEPENDENT_FINITE_NATIVE_COMPONENT'
report={'status':'SOURCE_RECONSTRUCTION_PASS_GRAMMAR_INSPECTION','utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__)),'inputs':inputs,'source_grammar':[formula(x)for x in ca],'target_grammar':[formula(x)for x in cb],'working_terms':len(t),'seconds':time.monotonic()-START,'native_replays':0,'proof_generation':False}
budget();raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576 and len(t)<50000
(HERE/'grammar-inspection.json').open('xb').write(raw)
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'working_terms':len(t),'source_grammar':report['source_grammar'],'target_grammar':report['target_grammar']},indent=2))
