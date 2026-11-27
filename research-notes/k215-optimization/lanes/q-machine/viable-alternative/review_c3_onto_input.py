"""Independent exact C3 Onto source and closed native proof audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='8e88d852b4bd76b0c789a95ee6f52fdce8eee78fc9802a0659badc6678e05c9b';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c3-canonical-onto-input-certificate.json',CP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(K/'native-c3-whole-witness-coordinate-certificate.json',WP);X=load(K/'x0-full-definition-block-v1.json',XP)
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
_,j=both(cbij);_,canonical=both(j);assert canonical==it(X,13606)
s=next(t for t in O['templates']if t['name']=='c3_emptySourceHasTypedUInverseWitnessFixed');prem,_=im(it(O,s['output']));ec,obij=both(prem);_,j=both(obij);_,old=both(j)
assert ec==it(O,30834)and obij==it(O,33628)and old==it(O,33622)
# Construct canonical Onto directly from the published macro definitions and active depth.
def Nb(a,b,probe=4096):return And(Q(probe,Iff(R(a,probe),R(b,probe))),Q(probe,Iff(R(probe,a),R(probe,b))))
def D(a,d):v=19+d;return Q(v,I(R(1,v),R(a,v)))
def AD(d,f):v=19+d;return Q(v,I(D(v,d+1),f(v,d+1)))
def ED(d,f):v=19+d;return Ex(v,And(D(v,d+1),f(v,d+1)))
def Sing(x,s,d):return AD(d,lambda v,e:Iff(R(s,v),Nb(v,x)))
def Dbl(x,y,s,d):return AD(d,lambda v,e:Iff(R(s,v),Or(Nb(v,x),Nb(v,y))))
def Pair(x,y,p,d):return ED(d,lambda s,e:ED(e,lambda t,f:And(Sing(x,s,f),And(Dbl(x,y,t,f),Dbl(s,t,p,f)))))
def App(row,x,y,d):return ED(d,lambda p,e:And(R(row,p),Pair(x,y,p,e)))
expected=AD(4,lambda y,d:I(App(19,y,y,d),ED(d,lambda x,e:App(21,x,y,e))))
assert canonical==expected and canonical!=AD(4,lambda y,d:I(App(19,y,y,d),ED(d,lambda x,e:App(21,y,x,e))))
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
def onto_at(a,y,x,probe):
 yy,t=all_dom(a);assert yy==y;cls,t=im(t);xx,app=ex_dom(t);assert xx==x;app_at(cls,19,y,y,probe);app_at(app,21,x,y,probe);return cls,app
cc,ca=onto_at(canonical,23,24,4096);oc,oa=onto_at(old,7,6,100)
assert(cc,ca,oc,oa)==tuple(it(c,i)for c,i in((X,13563),(X,13597),(O,30843),(O,33566)))
assert fv(canonical)==fv(old)=={1,19,21}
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
 assert len(c['terms'])==29812<50000 and len(c['templates'])==98
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 t=c['templates'][-1];assert t['name']=='canonicalC3Onto21Target19ToOldInverseOnto'and c['roots']==[t['name']]
 assert not(t['parameters']or t['guards'])and len(t['proof'])==15484 and len(t['disequalities'])==119
 assert {k:it(c,v)for k,v in c['definitions'].items()}=={'CanonicalC3Onto21Target19':canonical,'OldInverseOnto21Target19':old}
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
reject('wrong source field',lambda c:c['definitions'].__setitem__('CanonicalC3Onto21Target19',c['definitions']['OldInverseOnto21Target19']))
reject('wrong target field',lambda c:c['definitions'].__setitem__('OldInverseOnto21Target19',c['definitions']['CanonicalC3Onto21Target19']))
reject('bare old conclusion',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['OldInverseOnto21Target19']))
reject('extra parameter',lambda c:c['templates'][-1]['parameters'].append(0))
reject('altered inherited parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('wrong full source pin',lambda c:c.__setitem__('full_x0_sha256','0'*64))
for name,a,row,x,y,probe in [('canonical graph reversed',ca,21,23,24,4096),('old graph reversed',oa,21,7,6,100),('canonical target replaced by source',cc,17,23,23,4096),('old target wrong argument',oc,19,6,7,100)]:
 try:app_at(a,row,x,y,probe)
 except(AssertionError,KeyError,ValueError):negative.append(name)
 else:raise AssertionError(name)
for pos in(0,29,59,89,118):reject('native missing guard '+str(pos),lambda c,pos=pos:c['templates'][-1]['disequalities'].pop(pos),replay)
reject('native open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),replay)
def bad_mp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('native self MP',bad_mp,replay)
def bad_alpha(c):
 p={tuple(v):i for i,v in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and'Alpha'in r['args'][0]);r['args'][1][0]=p['NUM',21]
reject('native unpaid Alpha input',bad_alpha,replay)
def bad_gen(c):
 p={tuple(v):i for i,v in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=p['NUM',19]
reject('native GEN label replacement',bad_gen,replay)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_CANONICAL_ONTO_INPUT_PASS','certificate_sha256':CP,'canonical_source_sha256':XP,'relocated_inverse_sha256':WP,'native_parent_sha256':PP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'strict_native_reader_sha256':RP,'canonical_Onto':13606,'old_Onto':33622,'source_Bij':[13761,33628],'App_fields':[13563,13597,30843,33566],'expanded_App_checks':macros,'free_labels':[1,19,21],'native_templates':len(proved),'new_rows':15484,'literal_guards':119,'new_rule_counts':dict(rules),'negative_controls':negative,'seconds':time.monotonic()-START,'source_review_conditions':[],'required_corrections':[],'scope':'Exact closed native canonical Onto13606 -> old inverse Onto33622. All native rows replayed; source argument order, binders, guards and variance checked. No full Bij/C3/X0, weak-arithmetic or Lean/kernel claim.'}
with(OWN/'c3-onto-input-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))