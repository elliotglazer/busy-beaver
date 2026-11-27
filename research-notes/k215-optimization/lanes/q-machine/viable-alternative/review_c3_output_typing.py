"""Independent exact C3 output typing source and native proof audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='67451a4494f795a7e4205d640131575e8a9e1f8738f5d3bec73ce102285a2fa5';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c3-output-well-certificate.json',CP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);O=load(K/'native-c3-whole-witness-coordinate-certificate.json',WP);X=load(K/'x0-full-definition-block-v1.json',XP)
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
def Nb(a,b,probe=4096):return And(Q(probe,Iff(R(a,probe),R(b,probe))),Q(probe,Iff(R(probe,a),R(probe,b))))
def D(a,d):v=19+d;return Q(v,I(R(1,v),R(a,v)))
def AD(d,f):v=19+d;return Q(v,I(D(v,d+1),f(v,d+1)))
def ED(d,f):v=19+d;return Ex(v,And(D(v,d+1),f(v,d+1)))
def Sing(x,s,d):return AD(d,lambda v,e:Iff(R(s,v),Nb(v,x)))
def Dbl(x,y,s,d):return AD(d,lambda v,e:Iff(R(s,v),Or(Nb(v,x),Nb(v,y))))
def Pair(x,y,p,d):return ED(d,lambda s,e:ED(e,lambda t,f:And(Sing(x,s,f),And(Dbl(x,y,t,f),Dbl(s,t,p,f)))))
def App(row,x,y,d):return ED(d,lambda p,e:And(R(row,p),Pair(x,y,p,e)))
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

# Recover exact same-witness output fields from original whole source roots.
j=it(X,X['roots']['X0Inverse_X17'])
for v,count in ((19,0),(20,4),(21,0),(22,3)):
 _,j=ad(j,v)
 for _ in range(count):_,j=im(j)
bij,out=im(j);assert bij==it(X,13761)and out==it(X,14002)
v,j=ex(out);assert v==23;ndrow,j=both(j);v,j=ex(j);assert v==24;ndsupport,j=both(j);canonical,rest=both(j)
t=next(t for t in O['templates']if t['name']=='c3_emptySourceHasTypedUInverseWitnessFixed')
prem,out=im(it(O,t['output']));v,j=ex(out);assert v==23;odrow,j=both(j);v,j=ex(j);assert v==24;typed,graphs=both(j);odsupport,j=both(typed);old,restold=both(j)
assert (odrow,odsupport,old,ndrow,ndsupport,canonical)==tuple(it(c,i)for c,i in((O,6544),(O,6548),(O,6563),(X,29),(X,34),(X,851)))
assert canonical==AD(6,lambda p,d:AD(d,lambda x,e:AD(e,lambda y,f:I(And(R(23,p),Pair(x,y,p,f)),And(R(24,x),R(24,y))))))
well_checks=[]
def well_at(a,row,support,probe):
 p,t=all_dom(a);x,t=all_dom(t);y,t=all_dom(t);assert len({1,row,support,p,x,y,probe})==7
 ant,con=im(t);rp,pair=both(ant);sx,sy=both(con)
 assert rp==R(row,p)and sx==R(support,x)and sy==R(support,y)
 labs=pair_at(pair,x,y,p,probe)
 result={'row':row,'support':support,'outer_binders':[p,x,y],'pair_binders':labs,'probe':probe}
 well_checks.append(result);return p,x,y,pair,sx,sy
oldparts=well_at(old,23,24,100);newparts=well_at(canonical,23,24,4096)
assert fv(old)==fv(canonical)=={1,23,24}
source_defs={'OldC3OutputWell6563':old,'CanonicalC3OutputWell851':canonical,'OldDomain23':odrow,'OldDomain24':odsupport,'CanonicalDomain23':ndrow,'CanonicalDomain24':ndsupport}
def well_source(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==WP and c['full_x0_sha256']==XP
 assert len(c['terms'])<50000 and len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert {k:it(c,i)for k,i in c['definitions'].items()}==source_defs
 t=c['templates'][-1];assert t['name']=='oldC3OutputWell23Support24ToCanonical851'and c['roots']==[t['name']]
 assert not(t['parameters']or t['guards'])and len(t['proof'])==8722 and len(t['disequalities'])==110 and it(c,t['output'])==I(old,canonical)
 for a,b in t['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 assert not any(r['rule']in('HYP','SUBST','ALPHA','CODE_ALIAS_R00','GATE')for t in c['templates']for r in t['proof'])
 return Counter(r['rule']for r in t['proof'])
rules=well_source(C)
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
base=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert hashlib.sha256(base.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for z in ast.parse(reader.read_text()).body:
 if isinstance(z,ast.Assign)and isinstance(z.targets[0],ast.Tuple):break
 body.append(z)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
proved,sizes,depths,counts=replay(C);assert len(proved)==98 and not counts.get('CODE_ALIAS_R00',0)
# The two concrete CALLs consume an actually replayed finite domain theorem.
DP='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';DC='cea0e86c87b68248734e31c45b243102ae7d7b8f7f7bf9d351e045958cf758c6'
DParent=load(OWN/'native-domain-probe-schema-certificate.json',DP);Domains=load(K/'native-c3-output-domain-arrows-certificate.json',DC)
done,_,_,dcnt=replay(DParent);assert len(done)==113 and not dcnt.get('CODE_ALIAS_R00',0)
schema=done['domainProbe2ToFresh'];assert len(schema['parameters'])==2 and not schema['guards']and len(schema['disequalities'])==5
D2=lambda row,probe:Q(probe,I(R(1,probe),R(row,probe)))
assert(odrow,odsupport,ndrow,ndsupport)==(D2(23,2),D2(24,2),D2(23,24),D2(24,25))
def instantiate(args):
 assert len(args)==2;bd=dict(zip(schema['parameters'],args))
 @lru_cache(None)
 def go(i):
  if i in bd:return bd[i]
  t=DParent['terms'][i]
  if t[0]=='NUM':return N(t[1])
  assert t[0]in('I','Q','R','E');return mk(t[0],go(t[1]),go(t[2]))
 guards=[]
 for a,b in schema['disequalities']:
  a,b=ts[go(a)],ts[go(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];guards.append([a[1],b[1]])
 return go(schema['output']),guards
specs=[('output_graph23',23,24,odrow,ndrow),('output_support24',24,25,odsupport,ndsupport)]
def domains_check(d):
 assert d['format']=='concrete-c3-output-domain-arrows-v1'and d['parent_pins']=={'domain':DP}and d['parent_paths']=={'domain':'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json'}
 assert d['source_witness_sha256']==WP and d['full_x0_sha256']==XP and len(d['proofs'])==2
 gs=[]
 for p,(name,row,probe,a,b)in zip(d['proofs'],specs):
  assert p['name']==name and p['endpoint']==0 and len(p['proof'])==1 and it(d,p['source'])==a and it(d,p['target'])==b
  r=p['proof'][0];assert(r['rule'],r['parent'],r['export'])==('CALL','domain','domainProbe2ToFresh')
  args=[it(d,i)for i in r['args']];assert args==[N(row),N(probe)]
  out,g=instantiate(args);assert it(d,r['formula'])==it(d,p['output'])==out==I(a,b);gs.append(g)
 return gs
guards=domains_check(Domains)
negative=[]
def reject(name,edit,checker=well_source,obj=C):
 assert time.monotonic()-START<25;c=copy.deepcopy(obj);edit(c)
 try:checker(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError,StopIteration):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
for k in source_defs:reject('wrong literal field '+k,lambda c,k=k:c['definitions'].__setitem__(k,c['definitions']['OldC3OutputWell6563']if k!='OldC3OutputWell6563'else c['definitions']['CanonicalC3OutputWell851']))
reject('reverse Well polarity',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['OldC3OutputWell6563']))
reject('extra assumption',lambda c:c['templates'][-1]['parameters'].append(0))
reject('altered inherited proof',lambda c:c['templates'][0].__setitem__('output',0))
for name,f in [('canonical row/support exchanged',lambda:well_at(canonical,24,23,4096)),('old row/support exchanged',lambda:well_at(old,24,23,100)),('canonical Pair x/y reversed',lambda:pair_at(newparts[3],newparts[2],newparts[1],newparts[0],4096)),('old Pair x/y reversed',lambda:pair_at(oldparts[3],oldparts[2],oldparts[1],oldparts[0],100))]:
 try:f()
 except(AssertionError,KeyError,ValueError):negative.append(name)
 else:raise AssertionError(name)
for pos in(0,28,55,82,109):reject('missing native guard '+str(pos),lambda c,pos=pos:c['templates'][-1]['disequalities'].pop(pos),replay)
reject('native HYP insertion',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),replay)
def badmp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('native forward MP reference',badmp,replay)
def badgen(c):
 ix={tuple(t):i for i,t in enumerate(c['terms'])};next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN')['args'][0]=ix['NUM',23]
reject('native captured graph GEN',badgen,replay)
for j in(0,1):
 reject('domain wrong witness '+str(j),lambda c,j=j:c['proofs'][j]['proof'][0]['args'].__setitem__(0,22),domains_check,Domains)
 reject('domain wrong probe '+str(j),lambda c,j=j:c['proofs'][j]['proof'][0]['args'].__setitem__(1,22),domains_check,Domains)
 reject('domain bare conclusion '+str(j),lambda c,j=j:c['proofs'][j].__setitem__('output',c['proofs'][j]['target']),domains_check,Domains)
reject('domain receipt-only import',lambda c:c['proofs'][0]['proof'][0].__setitem__('export','review_pass'),domains_check,Domains)
reject('domain HYP rule',lambda c:c['proofs'][0]['proof'][0].__setitem__('rule','HYP'),domains_check,Domains)
reject('domain missing parent',lambda c:c['parent_pins'].__setitem__('domain','0'*64),domains_check,Domains)
for row,probe in((2,24),(23,2),(23,23),(24,1),(24,24)):
 try:instantiate([N(row),N(probe)])
 except(AssertionError,KeyError,ValueError):negative.append('domain false guard '+str((row,probe)))
 else:raise AssertionError((row,probe))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_OUTPUT_TYPING_PASS','well_certificate_sha256':CP,'domain_certificate_sha256':DC,'canonical_source_sha256':XP,'relocated_inverse_sha256':WP,'well_parent_sha256':PP,'domain_parent_sha256':DP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'strict_native_reader_sha256':RP,'source_fields':{'old':[6544,6548,6563],'canonical':[29,34,851]},'expanded_Well_checks':well_checks,'Well_free_labels':[1,23,24],'Well_native_templates':len(proved),'Well_new_rows':8722,'Well_literal_guards':110,'Well_new_rule_counts':dict(rules),'domain_native_templates':len(done),'domain_CALL_actuals':[[23,24],[24,25]],'domain_instantiated_guards':guards,'negative_controls':negative,'seconds':time.monotonic()-START,'required_corrections':[],'scope':'Same graph23/support24. Exact closed oldWell6563 -> canonicalWell851 and two actual domain CALLs. All native parent proofs replayed. No P/U/Bij/Inverse/C3 closure, arithmetic or Lean/kernel claim.'}
with(OWN/'c3-output-typing-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
