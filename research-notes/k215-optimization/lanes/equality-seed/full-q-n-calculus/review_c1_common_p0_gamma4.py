from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib,copy,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative'
START=time.monotonic()
def load(name,pin,folder=S):
 p=folder/name;raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
PINS={'w1':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','w2':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','outer':'39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd','source':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','intake':'f4dfe070e8505674f417903643e68635bbe8fc614b711ec4b99171002bb8b5a5','base':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c','gamma4':'2ca2c563141abccc4d402cf83e0c62520615e09d9a39d7782223f6ea4ee24774'}
w1=load('native-c1-whole-witness-coordinate-certificate.json',PINS['w1']);w2=load('native-c2-whole-witness-coordinate-certificate.json',PINS['w2'])
out=load('native-c1-whole-p-both-outer-certificate.json',PINS['outer']);src=load('x0-full-definition-block-v1.json',PINS['source']);intake=load('c1-common-p0-intake.json',PINS['intake'])
base=load('native-neighborhood-probe-change-certificate.json',PINS['base']);cert=load('native-c1-common-p0-gamma4-certificate.json',PINS['gamma4'])
# Independent canonical syntax arena. No producer parser/substitution imported.
T=[];intern={}
def node(k,*xs):
 key=(k,*xs)
 if key not in intern:
  assert len(T)<50000;intern[key]=len(T);T.append(key)
 return intern[key]
def importer(c):
 @lru_cache(None)
 def go(j):
  z=c['terms'][j]
  if z[0]=='NUM':assert type(z[1]) is int and z[1]>=0;return node(*z)
  assert z[0] in ('I','R','Q') and len(z)==3 and all(0<=i<j for i in z[1:])
  return node(z[0],go(z[1]),go(z[2]))
 return go
im1,im2,imo,ims,imc=map(importer,(w1,w2,out,src,cert))
N=lambda x:node('NUM',x);F=N(1)
I=lambda a,b:node('I',a,b)
R=lambda a,b:node('R',N(a),N(b))
Q=lambda x,a:node('Q',N(x),a)
neg=lambda a:I(a,F)
And=lambda a,b:neg(I(a,neg(b)))
Iff=lambda a,b:And(I(a,b),I(b,a))
def arrow(a):assert T[a][0]=='I';return T[a][1:]
def both(a):
 u,f=arrow(a);assert f==F;a,nb=arrow(u);b,f=arrow(nb);assert f==F;return a,b
def allD(a,x):assert T[a][:2]==('Q',N(x));return arrow(T[a][2])
def exists(a,x):
 q,f=arrow(a);assert f==F and T[q][:2]==('Q',N(x));a,f=arrow(T[q][2]);assert f==F;return a
def exD(a,x):return both(exists(a,x))
def parts(a,pair):
 da,a=allD(a,pair[0]);ds,a=allD(a,pair[1]);well,a=arrow(a);subset,p0=arrow(a)
 return da,ds,well,subset,p0
def split(a):
 r=[]
 for _ in range(10):x,a=both(a);r.append(x)
 return r+[a]
@lru_cache(None)
def fv(a):
 z=T[a]
 if z[0]=='NUM':assert a==F;return frozenset()
 if z[0]=='R':assert all(T[x][0]=='NUM' for x in z[1:]);return frozenset(T[x][1] for x in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q' and T[z[1]][0]=='NUM';return fv(z[2])-{T[z[1]][1]}
@lru_cache(None)
def labels(a):
 z=T[a]
 if z[0]=='NUM':assert a==F;return frozenset()
 if z[0]=='R':return frozenset(T[x][1] for x in z[1:])
 if z[0]=='I':return labels(z[1])|labels(z[2])
 return labels(z[2])|{T[z[1]][1]}
def substitute(a,x,y):
 events=[]
 @lru_cache(None)
 def go(a,x,y):
  z=T[a]
  if x==y or x not in fv(a):return a
  if z[0]=='R':return R(*(y if T[v][1]==x else T[v][1] for v in z[1:]))
  if z[0]=='I':return I(go(z[1],x,y),go(z[2],x,y))
  assert z[0]=='Q';v=T[z[1]][1];body=z[2];assert v!=x
  if v==y:
   fresh=max(labels(body)|{x,y})+1;events.append((v,fresh,x,y));body=go(body,v,fresh);v=fresh
  return Q(v,go(body,x,y))
 return go(a,x,y),events
def rename_labels(a,m):
 @lru_cache(None)
 def go(j):
  z=T[j]
  if z[0]=='NUM':return N(m(z[1]))
  return node(z[0],go(z[1]),go(z[2]))
 return go(a)
# Binding signature independent of spelling; used ONLY for definition comparisons.
BT=[];BI={}
def bn(k,*xs):
 z=(k,*xs)
 if z not in BI:BI[z]=len(BT);BT.append(z)
 return BI[z]
@lru_cache(None)
def binding(a,env=()):
 z=T[a]
 if z[0]=='NUM':assert a==F;return bn('F')
 if z[0]=='R':
  def v(t):
   k=T[t][1]
   return bn('bound',env.index(k)) if k in env else bn('free',k)
  return bn('R',v(z[1]),v(z[2]))
 if z[0]=='I':return bn('I',binding(z[1],env),binding(z[2],env))
 return bn('Q',binding(z[2],(T[z[1]][1],)+env))
# Source P is recovered through the actual supplied same-witness existential.
_,a=arrow(im1(w1['templates'][-1]['output']));_,a=exD(a,27);bundle,_=exD(a,28)
_,a=both(bundle);_,a=both(a);oldP,_=both(a);assert oldP==im1(7415)
assert parts(oldP,(17,21))[-1]==im1(7385)
# Target P is recovered through the actual C1 composition clause wrappers.
a=ims(src['roots']['X0Composition_X17']);assert a==ims(9457)
for row,support,count in ((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 _,a=allD(a,row);_,a=allD(a,support)
 for _ in range(count):_,a=arrow(a)
_,a=arrow(a);_,a=exD(a,27);_,a=exD(a,28);_,a=both(a);newP,_=both(a);assert newP==ims(7079)
lhs,aligned=arrow(imo(out['templates'][-1]['output']));assert lhs==oldP
oldp0=parts(aligned,(29,30))[-1];newp0=parts(newP,(29,30))[-1]
assert oldp0==imo(9149) and newp0==ims(7073)
computed,capture=substitute(im1(7385),17,29);assert computed==oldp0 and capture==[(29,101,17,29)]
assert substitute(computed,21,30)[0]==computed and fv(computed)==fv(newp0)=={1,29}
old,new=split(oldp0),split(newp0)
old_ids=[8764,8795,8831,8867,8893,8949,8980,9011,9047,9083,9119]
new_ids=[6141,6173,6431,6471,6498,6532,6598,6664,6881,6987,7043]
assert old==[imo(j) for j in old_ids] and new==[ims(j) for j in new_ids]
# Independent eleven-clause map, and two distinct capture phenomena.
perm={3:22,12:20,14:31,20:21,21:12,22:27,23:28,25:32,27:3,28:14,31:23,32:25}
assert rename_labels(im2(7385),lambda x:perm.get(x,x))==im1(7385)
common2,capture2=substitute(im2(7385),17,24);assert capture2==[(24,101,17,24)]
old2,new2=split(common2),split(ims(11484));mapping=[]
for k,(a,b,c,d) in enumerate(zip(old,new,old2,new2)):
 assert fv(a)==fv(b)=={1,29}
 assert rename_labels(d,lambda v:v+5 if 22<=v<4096 else v)==b
 assert rename_labels(c,lambda v:v+5 if 22<=v<4096 else v)!=a
 candidate,ev=substitute(rename_labels(c,lambda v:perm.get(v,v)),24,29)
 assert binding(candidate)==binding(a) and (candidate==a)==(k!=10)
 direct,ev1=substitute(split(im1(7385))[k],17,29);assert direct==a
 assert ev1==([(29,101,17,29)] if k==5 else [])
 assert ev==([(29,101,24,29)] if k==5 else [])
 entry=intake['clauses'][k]
 assert entry['index']==k and entry['c1_aligned_old_term']==old_ids[k] and entry['c1_canonical_term']==new_ids[k]
 assert entry['old_C2_finite_perm_then_free24to29_literal']==(k!=10)
 assert entry['old_C2_finite_perm_then_free24to29_binding_equal'] is True and entry['direct_closed_C2_proof_reusable'] is False
 assert entry['c1_capture_events']==[dict(old=v,new=w,substitute=[x,y]) for v,w,x,y in ev1]
 mapping.append({'index':k,'old':old_ids[k],'canonical':new_ids[k],'literal_after_comparison':candidate==a,'binding_equal_only':candidate!=a,'capture':ev1})
assert intake['whole_capture_events']==[dict(old=29,new=101,substitute=[17,29])]
# Read the exact Gamma4 equality-filter matrix, preserving each D/Well field.
def gamma4(a,roles):
 r,s,x,y=roles;dr,a=exD(a,r);ds,a=exD(a,s);well,fil=both(a);dx,a=allD(fil,x);dy,a=allD(a,y)
 fw,bw=both(a);at,rhs=arrow(fw);assert arrow(bw)==(rhs,at);ar,nb=both(rhs)
 return dict(domains=[dr,ds,dx,dy],well=well,appT=at,appR=ar,nb=nb)
gold=gamma4(old[4],(27,28,6,7));gnew=gamma4(new[4],(31,32,33,34))
def nb(x,y,q):return And(Q(q,Iff(R(x,q),R(y,q))),Q(q,Iff(R(q,x),R(q,y))))
assert gold['nb']==nb(6,7,100) and gnew['nb']==nb(33,34,4096)
assert fv(gold['well'])=={1,27,28} and fv(gnew['well'])=={1,31,32}
assert fv(gold['appT'])=={1,27,6,7} and fv(gold['appR'])=={1,29,6,7}
assert fv(gnew['appT'])=={1,31,33,34} and fv(gnew['appR'])=={1,29,33,34}
for fields,rs in ((gold,(27,28,6,7)),(gnew,(31,32,33,34))):
 assert all(fv(d)=={1,r} for d,r in zip(fields['domains'],rs))
# Independent previously source-bound native reader, not producer's checker.
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns);replay=ns['ns']['replay']
def check(c):
 assert len(c['templates'])==98 and c['templates'][:97]==base['templates'] and c['terms'][:len(base['terms'])]==base['terms']
 assert c['parent_certificate_sha256']==PINS['base'] and c['source_pin']==base['source_pin']
 assert c['aligned_whole_p_sha256']==PINS['outer'] and c['source_witness_sha256']==PINS['w1'] and c['full_x0_sha256']==PINS['source']
 assert c['source_p0_fields']==[9149,7073] and c['source_gamma_index']==4
 imp=importer(c);defs=c['definitions'];assert set(defs)=={'ActualAlignedOldGamma4_8893','CanonicalC1Gamma4_6498'}
 assert imp(defs['ActualAlignedOldGamma4_8893'])==old[4] and imp(defs['CanonicalC1Gamma4_6498'])==new[4]
 sc=c['templates'][-1];assert c['roots']==[sc['name']]==['c1AlignedP0Gamma4ToCanonicalGamma4']
 assert not sc['parameters'] and not sc['guards'] and imp(sc['output'])==I(old[4],new[4])
 assert len(sc['disequalities'])==177 and len(set(tuple(sorted(x)) for x in sc['disequalities']))==177
 for p,q in sc['disequalities']:
  p,q=c['terms'][p],c['terms'][q];assert p[0]==q[0]=='NUM' and type(p[1]) is type(q[1]) is int and p[1]!=q[1]
 assert all(r['rule'] in ('CALL','MP','GEN') for r in sc['proof'])
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 done,size,depth,counts=replay(c)
 return {'templates':len(done),'new_rows':len(sc['proof']),'literal_guards':177,'symbolic_tree_nodes':size[sc['name']],'proof_tree_depth':depth[sc['name']]}
result=check(cert);negative=[]
def bad(label,edit,native=False):
 c=copy.deepcopy(cert);edit(c)
 try:(replay if native else check)(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError('accepted '+label)
bad('wrong common P0 intake',lambda c:c['source_p0_fields'].__setitem__(0,7385))
bad('wrong Gamma index',lambda c:c.__setitem__('source_gamma_index',5))
bad('source dependency changed',lambda c:c.__setitem__('source_witness_sha256',PINS['w2']))
bad('conclusion substituted for implication',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CanonicalC1Gamma4_6498']))
bad('old clause supplied as new',lambda c:c['definitions'].__setitem__('CanonicalC1Gamma4_6498',c['definitions']['ActualAlignedOldGamma4_8893']))
for rule in ('HYP','SUBST','CODE_ALIAS_R00'):
 bad('unpaid rule '+rule,lambda c,r=rule:c['templates'][-1]['proof'][0].__setitem__('rule',r),True)
for idx in (0,88,176):bad('deleted guard '+str(idx),lambda c,i=idx:c['templates'][-1]['disequalities'].pop(i),True)
def mp_self(c):
 j,r=next((j,r) for j,r in enumerate(c['templates'][-1]['proof']) if r['rule']=='MP');r['args'][0]=j
bad('self-dependent MP',mp_self,True)
def future_gen(c):
 s=c['templates'][-1];next(r for r in s['proof'] if r['rule']=='GEN')['args'][1]=len(s['proof'])
bad('GEN of future row',future_gen,True)
def wrong_probe(c):
 r=next(r for r in c['templates'][-1]['proof'] if r['rule']=='CALL' and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
bad('reversed probe direction',wrong_probe,True)
def reverse_root(c):
 s=c['templates'][-1];t=c['terms'][s['output']];c['terms'].append(['I',t[2],t[1]]);s['output']=len(c['terms'])-1
bad('unproved reverse implication',reverse_root,True)
assert time.monotonic()-START<25
report={'status':'INDEPENDENT_C1_INTAKE_AND_SINGLE_GAMMA4_NATIVE_PASS','utc':datetime.now(timezone.utc).isoformat(),'pins':PINS,'native_result':result,'clause_map_definition_only':mapping,'capture_distinction':'Actual C1 common input captures binder29 only in Gamma5. Gamma10 comparison differs because C2 common input already freshened24 to101; binding equality is not a native proof.','negative_controls':negative,'seconds':time.monotonic()-START,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact source intake and single closed8893->6498 native proof. C1 whole witness and paid outer pin inspected as source interfaces, not re-replayed. No other C1 clause, P0 assembly, whole P, U, X0, numeral-bound or kernel claim.'}
p=H/'c1-common-p0-gamma4-independent-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
