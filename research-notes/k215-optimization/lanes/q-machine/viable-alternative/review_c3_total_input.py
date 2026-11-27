"""Independent exact C3 Total source and closed native proof audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='5c592afccdfb572f4fe0168e6ad4c414aaa3a3b9ec452e997eba1cc2d7691e47';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c3-canonical-range-input-certificate.json',CP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(K/'native-c3-whole-witness-coordinate-certificate.json',WP);X=load(K/'x0-full-definition-block-v1.json',XP)
# Independent bounded structural pool; numerical labels and formula false stay typed.
ts=[];pool={}
def mk(*t):
 if t not in pool:assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
 return pool[t]
def it(c,j):
 @lru_cache(None)
 def go(i):
  assert type(i)is int and 0<=i<len(c['terms']);a=c['terms'][i]
  if a[0]in('NUM','VAR'):return mk(*a)
  assert a[0]in('I','R','E','Q')and len(a)==3 and all(type(v)is int and 0<=v<i for v in a[1:]);return mk(a[0],go(a[1]),go(a[2]))
 return go(j)
N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);R=lambda a,b:mk('R',N(a),N(b));Q=lambda a,b:mk('Q',N(a),b);Neg=lambda a:I(a,F);And=lambda a,b:Neg(I(a,Neg(b)));Or=lambda a,b:I(Neg(a),b);Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda a,b:Neg(Q(a,Neg(b)))
def im(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):a,z=im(j);assert z==F;a,b=im(a);b,z=im(b);assert z==F;return a,b
def qall(j):assert ts[j][0]=='Q'and ts[ts[j][1]][0]=='NUM';return ts[ts[j][1]][1],ts[j][2]
def ex(j):q,z=im(j);assert z==F;n,a=qall(q);a,z=im(a);assert z==F;return n,a
def ad(j,n):v,a=qall(j);assert v==n;return im(a)
@lru_cache(None)
def fv(j):
 a=ts[j]
 if a[0]=='NUM':assert a==('NUM',1);return frozenset()
 if a[0]=='R':assert all(ts[v][0]=='NUM'and ts[v][1]>0 for v in a[1:]);return frozenset(ts[v][1]for v in a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 assert a[0]=='Q';return fv(a[2])-{ts[a[1]][1]}
# Recover both arrows from actual enclosing source roots, without producer imports.
j=it(X,X['roots']['X0Inverse_X17']);domain=[];guards=[]
for v,count in((19,0),(20,4),(21,0),(22,3)):
 d,j=ad(j,v);domain.append(d)
 for _ in range(count):a,j=im(j);guards.append(a)
cbij,cout=im(j);assert cbij==it(X,13761)and cout==it(X,14002)
j,_=both(cbij);_,canonical=both(j);assert canonical==it(X,13752)
s=next(t for t in O['templates']if t['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');prem,_=im(it(O,s['output']));ec,obij=both(prem);j,_=both(obij);_,old=both(j)
assert ec==it(O,30834)and obij==it(O,33628)and old==it(O,33594)
# Construct canonical Total directly from the published macro definitions and active depth.
def Nb(a,b,probe=4096):return And(Q(probe,Iff(R(a,probe),R(b,probe))),Q(probe,Iff(R(probe,a),R(probe,b))))
def D(a,d):v=19+d;return Q(v,I(R(1,v),R(a,v)))
def AD(d,f):v=19+d;return Q(v,I(D(v,d+1),f(v,d+1)))
def ED(d,f):v=19+d;return Ex(v,And(D(v,d+1),f(v,d+1)))
def Sing(x,s,d):return AD(d,lambda v,e:Iff(R(s,v),Nb(v,x)))
def Dbl(x,y,s,d):return AD(d,lambda v,e:Iff(R(s,v),Or(Nb(v,x),Nb(v,y))))
def Pair(x,y,p,d):return ED(d,lambda s,e:ED(e,lambda t,f:And(Sing(x,s,f),And(Dbl(x,y,t,f),Dbl(s,t,p,f)))))
def App(row,x,y,d):return ED(d,lambda p,e:And(R(row,p),Pair(x,y,p,e)))
expected=AD(4,lambda x,d:I(App(17,x,x,d),ED(d,lambda y,e:And(App(21,x,y,e),AD(e,lambda z,f:I(App(21,x,z,f),Nb(z,y)))))))
assert canonical==expected
# Parse every expanded App independently, permitting the actual old local binder labels.
macros=[]
def domain_at(a,x):
 z,t=qall(a);assert z>0 and z not in(1,x);assert t==I(R(1,z),R(x,z))
def all_dom(a):z,t=qall(a);d,b=im(t);domain_at(d,z);return z,b
def ex_dom(a):z,t=ex(a);d,b=both(t);domain_at(d,z);return z,b
def sing_at(a,x,s,probe):
 z,t=all_dom(a);assert z not in(1,x,s,probe);assert t==Iff(R(s,z),Nb(z,x,probe));return z
def dbl_at(a,x,y,s,probe):
 z,t=all_dom(a);assert z not in(1,x,y,s,probe);assert t==Iff(R(s,z),Or(Nb(z,x,probe),Nb(z,y,probe)));return z
def pair_at(a,x,y,p,probe):
 s,t=ex_dom(a);z,t=ex_dom(t);assert len({1,p,s,z,probe})==5 and not({s,z}&{x,y});a,b=both(t);b,c=both(b)
 v1=sing_at(a,x,s,probe);v2=dbl_at(b,x,y,z,probe);v3=dbl_at(c,s,z,p,probe)
 return[s,z,v1,v2,v3]
def app_at(a,row,x,y,probe):
 p,t=ex_dom(a);assert p not in(1,row,x,y,probe);r,pair=both(t);assert r==R(row,p)
 labs=pair_at(pair,x,y,p,probe);macros.append({'row':row,'arguments':[x,y],'pair_binder':p,'local_binders':labs,'probe':probe});return labs
def total_at(a,x,y,z,probe):
 xx,t=all_dom(a);assert xx==x;cls,t=im(t);yy,t=ex_dom(t);assert yy==y;graph,t=both(t);zz,t=all_dom(t);assert zz==z;other,eq=im(t)
 assert eq==Nb(z,y,probe)
 app_at(cls,17,x,x,probe);app_at(graph,21,x,y,probe);app_at(other,21,x,z,probe);return cls,graph,other,eq
cs,cg,co,cn=total_at(canonical,23,24,25,4096);os,og,oo,on=total_at(old,6,7,13,100)
assert(cs,cg,co,cn,os,og,oo,on)==tuple(it(c,i)for c,i in((X,13665),(X,1374),(X,13722),(X,13737),(O,30831),(O,33566),(O,33579),(O,31946)))
assert fv(canonical)==fv(old)=={1,17,21}
assert fv(cn)=={25,24}and fv(on)=={13,7}
# Binding-incidence comparison is diagnostic only; the native rows below pay all changes.
dbpool={}
def dbintern(x):
 if x not in dbpool:dbpool[x]=len(dbpool)
 return dbpool[x]
@lru_cache(None)
def db(j,scope=()):
 a=ts[j]
 if a[0]=='NUM':assert a==('NUM',1);return dbintern(('F',))
 if a[0]=='I':return dbintern(('I',db(a[1],scope),db(a[2],scope)))
 if a[0]=='Q':return dbintern(('Q',db(a[2],(ts[a[1]][1],)+scope)))
 assert a[0]=='R'
 def v(i):n=ts[i][1];return('B',scope.index(n))if n in scope else('V',n)
 return dbintern(('R',v(a[1]),v(a[2])))
assert db(canonical)==db(old)
def source_check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==WP and c['full_x0_sha256']==XP
 assert len(c['terms'])==43346<50000 and len(c['templates'])==98
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 t=c['templates'][-1];assert t['name']=='canonicalC3Total21X17ToOldInverseTotal'and c['roots']==[t['name']]
 assert not(t['parameters']or t['guards'])and len(t['proof'])==24976 and len(t['disequalities'])==158
 assert {k:it(c,v)for k,v in c['definitions'].items()}=={'CanonicalC3Total21X17':canonical,'OldInverseTotal21X17':old}
 assert it(c,t['output'])==I(canonical,old)
 for a,b in t['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for t in c['templates']for r in t['proof'])
 return Counter(r['rule']for r in t['proof'])
rules=source_check(C)
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
base=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert hashlib.sha256(base.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for z in ast.parse(reader.read_text()).body:
 if isinstance(z,ast.Assign)and isinstance(z.targets[0],ast.Tuple):break
 body.append(z)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
proved,sizes,depths,counts=replay(C);assert len(proved)==98
negative=[]
def reject(name,edit,check=source_check):
 assert time.monotonic()-START<25;c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,ValueError,TypeError,IndexError,StopIteration):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
reject('wrong source field',lambda c:c['definitions'].__setitem__('CanonicalC3Total21X17',c['definitions']['OldInverseTotal21X17']))
reject('wrong target field',lambda c:c['definitions'].__setitem__('OldInverseTotal21X17',c['definitions']['CanonicalC3Total21X17']))
reject('bare old conclusion',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['OldInverseTotal21X17']))
reject('extra parameter',lambda c:c['templates'][-1]['parameters'].append(0))
reject('altered inherited parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('wrong full source pin',lambda c:c.__setitem__('full_x0_sha256','0'*64))
for name,a,row,x,y,probe in [('canonical chosen graph reversed',cg,21,24,23,4096),('old chosen graph reversed',og,21,7,6,100),('canonical comparison graph reversed',co,21,25,23,4096),('old comparison graph reversed',oo,21,13,6,100),('canonical source uses chosen output',cs,17,24,24,4096),('old source uses comparison value',os,17,13,13,100)]:
 try:app_at(a,row,x,y,probe)
 except(AssertionError,KeyError,ValueError):negative.append(name)
 else:raise AssertionError(name)
for name,a,x,y,z,probe in [('canonical existential conflated',canonical,23,23,25,4096),('old uniqueness conflated',old,6,7,7,100)]:
 try:total_at(a,x,y,z,probe)
 except(AssertionError,KeyError,ValueError):negative.append(name)
 else:raise AssertionError(name)
assert cn!=Nb(25,25)and cn!=Nb(25,23)and on!=Nb(13,13,100)and on!=Nb(13,6,100)
negative.extend(['canonical uniqueness retains chosen output','old uniqueness retains chosen output'])
for pos in(0,39,79,118,157):reject('native missing guard '+str(pos),lambda c,pos=pos:c['templates'][-1]['disequalities'].pop(pos),replay)
reject('native open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),replay)
def bad_mp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('native self MP',bad_mp,replay)
def bad_alpha(c):
 p={tuple(v):i for i,v in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and'Alpha'in r['args'][0]);r['args'][1][0]=p['NUM',21]
reject('native unpaid Alpha input',bad_alpha,replay)
def bad_gen(c):
 p={tuple(v):i for i,v in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=p['NUM',17]
reject('native GEN label replacement',bad_gen,replay)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_CANONICAL_TOTAL_INPUT_PASS','certificate_sha256':CP,'canonical_source_sha256':XP,'relocated_inverse_sha256':WP,'native_parent_sha256':PP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'strict_native_reader_sha256':RP,'canonical_Total':13752,'old_Total':33594,'source_Bij':[13761,33628],'source_class_Apps_Nb_fields':[13665,1374,13722,13737,30831,33566,33579,31946],'expanded_App_checks':macros,'free_labels':[1,17,21],'native_templates':len(proved),'new_rows':24976,'literal_guards':158,'new_rule_counts':dict(rules),'negative_controls':negative,'seconds':time.monotonic()-START,'source_review_conditions':[],'required_corrections':[],'scope':'Exact closed native canonical Total13752 -> old inverse Total33594. All native rows replayed; source class, both graph orientations, same existential witness in uniqueness Nb, binders, guards and variance checked. No full Bij/C3/X0, weak-arithmetic or Lean/kernel claim.'}
with(OWN/'c3-range-input-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))