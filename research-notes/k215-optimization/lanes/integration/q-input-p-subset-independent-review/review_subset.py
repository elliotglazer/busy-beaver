"""Independent complete-source and bounded native review of one Subset leaf."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime, timezone
import ast,copy,hashlib,json,time
START=time.monotonic()
W=Path(__file__).resolve().parents[3]
SELF=Path(__file__);OUT=SELF.with_suffix('.json');assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS={
 'candidate':('lanes/integration/q-input-p-subset/native-input-p-subset-certificate.json','f17e2073259d05058de83c062b9cbf6b698cbd21a16c1eff606281db978e19a6'),
 'enclosing_intake':('lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json','26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4'),
 'canonical':('lanes/k-schema/viable-alternative/x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'whole_u':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-existsupport4097-to32-linked-certificate.json','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'),
 'fields':('lanes/equality-seed/full-q-n-calculus/native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'parent':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'checker':('lanes/logical-basis/bb195-metatheory/check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':('lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'native_base':('lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'native_source_audit':('lanes/k-schema/viable-alternative/q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')}
inputs={};docs={}
for key,(name,pin)in PINS.items():
 p=W/name;raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 inputs[key]={'path':name,'sha256':pin,'bytes':len(raw)}
 if p.suffix=='.json':
  docs[key]=json.loads(raw);n=len(docs[key].get('terms',[]));assert n<50000;inputs[key]['terms']=n
# Independent syntax reader. None of the Subset producer/helper modules is read or imported.
ts=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ts);ts.append(t)
 return pool[t]
def num(v):return mk('NUM',v)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',num(v),b)
F=num(1)
def read(c):
 out=[]
 for j,t in enumerate(c['terms']):
  if t[0]in('NUM','VAR'):z=tuple(t)
  else:
   assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(i)is int and 0<=i<j for i in t[1:]);z=(t[0],out[t[1]],out[t[2]])
  out.append(mk(*z))
 return out
maps={k:read(docs[k])for k in ['canonical','whole_u','fields','enclosing_intake']}
def at(k,j):return maps[k][j]
def pair(j,k='I'):
 t=ts[j];assert t[0]==k;return t[1:]
def both(j):
 j,f=pair(j);assert f==F;a,nb=pair(j);b,f=pair(nb);assert f==F;return a,b
def ad(j,v):
 z,b=pair(j,'Q');assert z==num(v);return pair(b)
def ed(j,v):
 q,f=pair(j);assert f==F;z,b=pair(q,'Q');assert z==num(v);b,f=pair(b);assert f==F;return both(b)
def ufields(j):
 dr,j=ad(j,29);ds,j=ad(j,30);ws,j=pair(j);ps,j=pair(j)
 dt,j=ed(j,31);du,j=ed(j,32);wt,j=both(j);pt,union=both(j)
 return [dr,ds,ws,ps,dt,du,wt,pt,union]
def pfields(j):
 r,_=pair(j,'Q');r=ts[r][1];dr,j=ad(j,r)
 s,_=pair(j,'Q');s=ts[s][1];ds,j=ad(j,s)
 well,j=pair(j);subset,p0=pair(j);return r,s,dr,ds,well,subset,p0
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):
  assert all(ts[v][0]=='NUM'for v in t[1:]);return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 assert t[0]=='Q'and ts[t[1]][0]=='NUM';return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{ts[t[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,x,y):
 if x==y or x not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[num(y if ts[v][1]==x else ts[v][1])for v in t[1:]])
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=ts[t[1]][1];b=t[2];assert z!=x
 if z==y:
  fresh=1+max(labels(b)|{x,y});captures.append([x,y,z,fresh]);b=sub(b,z,fresh);z=fresh
 return Q(z,sub(b,x,y))
@lru_cache(None)
def normal(j,ctx=()):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return('F',)
 if t[0]in('R','E'):return(t[0],*[(('b',ctx.index(ts[v][1]))if ts[v][1]in ctx else('f',ts[v][1]))for v in t[1:]])
 if t[0]=='I':return('I',normal(t[1],ctx),normal(t[2],ctx))
 assert t[0]=='Q';return('Q',normal(t[2],(ts[t[1]][1],)+ctx))
# Follow actual C1 ancestry. The path is checked against the pinned intake,
# but all field formulas and both full P expressions are reconstructed here.
path=[2]*31+[1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,1]
# Keep the literal complete path, not a guessed depth or a trusted field label.
path=docs['enclosing_intake']['source_path_to_canonical_u']
assert len(path)==51 and path==[2]*31+[1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,2,1,1,1]
j=at('canonical',9457)
for side in path:
 assert side in(1,2)and ts[j][0]in('I','Q');j=ts[j][side]
assert j==at('canonical',9325)
cf=ufields(j);assert cf==[at('canonical',i)for i in [723,728,3209,8084,1006,1011,4246,9292,9301]]
u=docs['whole_u'];um=maps['whole_u'];uin,uout=pair(um[u['output']])
assert uin==um[u['definitions']['InputWholeU']]and uout==um[u['definitions']['OutputWholeU']]
assert um[u['proof'][u['endpoint']]['formula']]==um[u['output']]
tf=ufields(uout);assert tf==[at('fields',j)for j in docs['fields']['definitions']['old_fields']]
P=cf[3];T=tf[3];assert P==at('canonical',8084)and T==at('fields',1842)
cp,mp=pfields(P),pfields(T)
assert cp[:2]==(31,32)and mp[:2]==(26,27)
assert cp[2:]==tuple(at('canonical',i)for i in [1006,1011,4246,7117,8078])
assert mp[2:]==tuple(at('fields',i)for i in [17,22,307,408,1836])
assert free(P)==free(T)=={1,29}
v,b=pair(P,'Q');assert v==num(31);Pfirst=Q(26,sub(b,31,26))
v,b=pair(Pfirst,'Q');d,inner=pair(b);v,b=pair(inner,'Q');assert v==num(32)
Aligned=Q(26,I(d,Q(27,sub(b,32,27))))
A=mp[5];B=pfields(Aligned)[5];O=cp[5]
assert A==at('fields',408)and O==at('canonical',7117)
assert B==sub(sub(O,31,26),32,27)
assert A!=B and free(A)==free(B)=={1,26,29}and normal(A)==normal(B)
assert not captures
im=maps['enclosing_intake'];defs=docs['enclosing_intake']['definitions']
for key,value in {'CanonicalInputP8084':P,'IntermediateInputP1842':T,'BothOuterAlignedP':Aligned,'RetainedCanonicalSubset':B,'IntermediateSubset408':A,'subset_contravariant_required':I(A,B)}.items():assert im[defs[key]]==value
# Check every constructor of the typed, expanded App/Pair/Nb grammar.
class Reader:
 def neg(self,j):a,f=pair(j);assert f==F;return a
 def iff(self,j):a,b=both(j);x,y=pair(a);assert pair(b)==(y,x);return x,y
 def q(self,j):v,b=pair(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
 def atom(self,j,a,b):assert ts[j]==('R',num(a),num(b))
 def dom(self,j,r):p,b=self.q(j);assert p not in(1,r);a,b=pair(b);self.atom(a,1,p);self.atom(b,r,p)
 def alld(self,j):v,b=self.q(j);d,b=pair(b);self.dom(d,v);return v,b
 def exd(self,j):v,b=self.q(self.neg(j));d,b=both(self.neg(b));self.dom(d,v);return v,b
 def nb(self,j,x,y):
  a,b=both(j);p,a=self.q(a);q,b=self.q(b);assert p==q==4096 and p not in(x,y)
  u,v=self.iff(a);self.atom(u,x,p);self.atom(v,y,p)
  u,v=self.iff(b);self.atom(u,p,x);self.atom(v,p,y)
 def sing(self,j,x,s):v,b=self.alld(j);assert v not in(1,x,s);a,b=self.iff(b);self.atom(a,s,v);self.nb(b,v,x)
 def dbl(self,j,x,y,s):
  v,b=self.alld(j);assert v not in(1,x,y,s);a,b=self.iff(b);self.atom(a,s,v);a,b=pair(b);self.nb(self.neg(a),v,x);self.nb(b,v,y)
 def paircode(self,j,x,y,p):
  s,j=self.exd(j);t,j=self.exd(j);assert s!=t and not({s,t}&{1,x,y,p})
  a,b=both(j);b,c=both(b);self.sing(a,x,s);self.dbl(b,x,y,t);self.dbl(c,s,t,p)
 def app(self,j,r,x,y):
  p,b=self.exd(j);assert p not in(1,r,x,y);a,b=both(b);self.atom(a,r,p);self.paircode(b,x,y,p)
 def subset(self,j,x,y):
  xx,b=self.alld(j);yy,b=self.alld(b);assert(xx,yy)==(x,y)
  assert len({1,26,29,x,y})==5;a,b=pair(b);self.app(a,26,x,y);self.app(b,29,x,y)
  assert free(j)=={1,26,29};return a,b
rd=Reader();appsA=rd.subset(A,28,4097);appsB=rd.subset(B,33,34)
SEM=W/'lanes/equality-seed/full-q/concrete-interpretation'
for name,pin in docs['canonical']['sources'].items():
 p=SEM/name;assert sha(p)==pin;inputs['semantics/'+name]={'path':str(p.relative_to(W)),'sha256':pin,'bytes':p.stat().st_size}
EXPECTED={'InputIntermediateSubset408':A,'OutputRetainedCanonicalSubset7117':B,'OriginalCanonicalSubset7117':O,'CanonicalInputP8084':P,'IntermediateInputP1842':T}
POSITIONS={'canonical_input_p':8084,'intermediate_input_p':1842,'original_canonical_subset':7117,'intermediate_subset':408,'selected_substitutions':[[31,26],[32,27]],'input_member_binders':[28,4097],'output_member_binders':[33,34],'free_labels':[1,26,29]}
ROOTNAME='canonicalInputPIntermediateSubsetToRetainedCanonical';c=docs['candidate'];par=docs['parent']
def source_check(q):
 assert q['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 for field,key in [('source_U_pin','whole_u'),('field_intake_pin','fields'),('canonical_X0_pin','canonical'),('source_intake_sha256','enclosing_intake'),('parent_certificate_sha256','parent')]:assert q[field]==PINS[key][1]
 assert q['source_positions']==POSITIONS
 assert len(par['templates'])==97 and len(q['templates'])==98
 assert q['templates'][:97]==par['templates']and q['terms'][:len(par['terms'])]==par['terms']
 qm=read(q);assert {k:qm[v]for k,v in q['definitions'].items()}==EXPECTED
 r=q['templates'][-1];assert q['roots']==[ROOTNAME]==[r['name']]
 assert not r['parameters']and not r['guards']and qm[r['output']]==I(A,B)
 assert all(q['terms'][a][0]==q['terms'][b][0]=='NUM'and q['terms'][a][1]!=q['terms'][b][1]for a,b in r['disequalities'])
 return r
root=source_check(c)
negative=[]
def expect_failure(label,fn):
 try:fn()
 except(AssertionError,KeyError,IndexError,TypeError,ValueError,StopIteration):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
def source_negative(label,edit):
 q=copy.deepcopy(c);edit(q);expect_failure(label,lambda:source_check(q))
source_negative('wrong source pin',lambda q:q.__setitem__('source_U_pin','0'*64))
source_negative('wrong retained canonical source',lambda q:q['definitions'].__setitem__('OutputRetainedCanonicalSubset7117',q['definitions']['OriginalCanonicalSubset7117']))
source_negative('unconditional Subset conclusion',lambda q:q['templates'][-1].__setitem__('output',q['definitions']['OutputRetainedCanonicalSubset7117']))
source_negative('open order premise',lambda q:q['templates'][-1].__setitem__('guards',[[0,1]]))
source_negative('inherited template changed',lambda q:q['templates'][0].__setitem__('output',q['definitions']['InputIntermediateSubset408']))
expect_failure('ambient relation29 replaced by support27',lambda:rd.subset(sub(A,29,27),28,4097))
expect_failure('intermediate binder4097 treated as29',lambda:rd.subset(A,28,29))
expect_failure('retained binder34 treated as4097',lambda:rd.subset(B,33,4097))
expect_failure('ambient App replaced by tested relation App',lambda:rd.app(appsA[0],29,28,4097))
expect_failure('ambient App changed to diagonal',lambda:rd.app(sub(appsA[1],4097,28),29,28,4097))
_,body=pair(A,'Q');_,body=pair(body)
expect_failure('outer member domain omitted',lambda:rd.subset(Q(28,body),28,4097))
# Native checker source was read before use. Import only setup; no top-level
# checker tests, producer code, proof compilation, or output generation runs.
CHECKER=W/PINS['checker'][0];setup=[]
for stmt in ast.parse(CHECKER.read_text()).body:
 if isinstance(stmt,ast.Assign)and isinstance(stmt.targets[0],ast.Tuple):break
 setup.append(stmt)
env={'__file__':str(CHECKER)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(CHECKER),'exec'),env)
replay=env['ns']['replay'];metrics={}
for key,doc in [('parent',par),('candidate',c)]:
 tick=time.monotonic();done,sizes,depths,counts=replay(doc)
 assert len(done)==(97 if key=='parent'else 98)and not counts.get('CODE_ALIAS_R00',0)
 metrics[key]={'seconds':time.monotonic()-tick,'templates':len(done),'rows':sum(len(s['proof'])for s in doc['templates']),'rules':dict(counts)}
 assert time.monotonic()-START<20
seen=set();primitives=Counter();calls=Counter()
def visit(name,j):
 if(name,j)in seen:return
 seen.add((name,j));r=done[name]['proof'][j];kind,args=r['rule'],r['args']
 if kind=='CALL':calls[args[0]]+=1;visit(args[0],done[args[0]]['endpoint'])
 elif kind=='MP':
  for p in args:visit(name,p)
 elif kind=='GEN':visit(name,args[1])
 else:primitives[kind]+=1
visit(ROOTNAME,root['endpoint'])
assert not(set(primitives)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
assert root['endpoint']==len(root['proof'])-1
# Select a guard demonstrably required by a CALL in the actual root proof.
ct=c['terms'];cpool={tuple(t):i for i,t in enumerate(ct)};needed=set()
for row in root['proof']:
 if row['rule']!='CALL':continue
 target,args,_=row['args'];sch=done[target];mapping=dict(zip(sch['parameters'],args))
 @lru_cache(None)
 def inst(j):
  if j in mapping:return mapping[j]
  t=ct[j];return cpool[(t[0],inst(t[1]),inst(t[2]))]if t[0]in('I','Q','R','E')else j
 for a,b in sch.get('disequalities',[]):needed.add(frozenset((inst(a),inst(b))))
declared={frozenset(p)for p in root['disequalities']};assert needed and needed<=declared
remove_pair=next(p for p in root['disequalities']if frozenset(p)in needed)
def native_negative(label,edit):
 q=copy.deepcopy(c);edit(q);expect_failure(label,lambda:replay(q));assert time.monotonic()-START<25
native_negative('required actual CALL guard removed',lambda q:q['templates'][-1]['disequalities'].remove(remove_pair))
ni=next(i for i,r in enumerate(root['proof'])if r['rule']=='MP')
ng=next(i for i,r in enumerate(root['proof'])if r['rule']=='GEN')
nc=next(i for i,r in enumerate(root['proof'])if r['rule']=='CALL')
native_negative('modus ponens reversed',lambda q:q['templates'][-1]['proof'][ni]['args'].reverse())
native_negative('generalization takes future premise',lambda q:q['templates'][-1]['proof'][ng]['args'].__setitem__(1,ng))
native_negative('circular root call',lambda q:q['templates'][-1]['proof'][nc]['args'].__setitem__(0,ROOTNAME))
native_negative('unproved substitution inference',lambda q:q['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
native_negative('unproved code alias inference',lambda q:q['templates'][-1]['proof'][0].__setitem__('rule','CODE_ALIAS_R00'))
native_negative('native endpoint changed',lambda q:q['templates'][-1].__setitem__('output',q['definitions']['OutputRetainedCanonicalSubset7117']))
# Recheck every original input to make the read-only boundary explicit.
for key,(name,pin)in PINS.items():assert sha(W/name)==pin
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_INPUT_P_SUBSET_SOURCE_NATIVE_CONSUMPTION_PASS','reviewer_sha256':sha(SELF),'inputs':inputs,'certificate_sha256':PINS['candidate'][1],'export':ROOTNAME,'arrow':'intermediateSubset408 -> S(S(canonicalSubset7117,31,26),32,27)','source_path':path,'source_positions':POSITIONS,'full_P_ancestry_reconstructed':True,'outer_substitution_capture_events':captures,'source_member_binders':[28,4097],'retained_member_binders':[33,34],'free_endpoint_labels':[1,26,29],'expanded_App_checks':4,'full_Pair_Sing_Dbl_Nb_and_domain_checks':True,'source_only_alpha_equivalence':True,'native_replays':metrics,'root_rows':len(root['proof']),'reachable_root_rows':sum(n==ROOTNAME for n,j in seen),'reachable_all_native_rows':len(seen),'reachable_calls':dict(calls),'reachable_primitives':dict(primitives),'true_literal_disequality_guards':len(declared),'direct_root_CALL_required_guards':len(needed),'root_parameters':0,'root_order_guards':0,'negative_controls':negative,'candidate_bytes':inputs['candidate']['bytes'],'candidate_serialized_terms':inputs['candidate']['terms'],'seconds':time.monotonic()-START,'scope':'One exact contravariant input-P Subset leaf with expanded syntax and finite native proof checked. No full P/P0/U/X0, literal-machine consequence or Lean/Rocq kernel theorem. Parent 97-template native rules replayed; accepted intermediate whole-U is a pinned source interface and was not re-audited here.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;OUT.write_bytes(raw)
print(json.dumps({k:report[k]for k in ['status','reviewer_sha256','certificate_sha256','root_rows','reachable_root_rows','reachable_all_native_rows','true_literal_disequality_guards','direct_root_CALL_required_guards','negative_controls','seconds']},indent=2))
print('receipt_sha256',sha(OUT))
