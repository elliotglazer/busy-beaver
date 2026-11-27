"""Source-only exact remaining Gamma1 steps and paid-library coverage; no proof production."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,time
START=time.monotonic();SELF=Path(__file__).resolve();OUT=SELF.parent;W=OUT.parents[2]
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/'
PINS={
 'C1':(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'specialization':(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'independent_raw_contract':('lanes/integration/q-old-output-pt-source-review/required-formulas.json','31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'),
 'independent_stage1_contract':('lanes/integration/q-old-output-gamma01-independent-review/source-contracts.json','ef8724c6fc44f3f65226d91bc30fd1826aafddf725767b444b89a9e6c2067784'),
 'stage1':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-inner-support-certificate.json','78ee70efa022c13a424a755e7523cb5d9876d795ec285109b51cdea08057afcb'),
 'stage2':('lanes/integration/q-old-output-gamma1/native-old-output-gamma1-output-row-certificate.json','0c12391ac04771a876151219c81043bca8d97a3b11ac1bc5c033d657350563db'),
 'ops':(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
docs={};inputs={}
for k,(p,h)in PINS.items():
 raw=(W/p).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==h
 docs[k]=json.loads(raw);assert len(docs[k].get('terms',[]))<50000
 inputs[k]={'path':p,'sha256':h,'bytes':len(raw),'terms':len(docs[k].get('terms',[]))}
t=[];pool={}
def mk(*r):
 if r not in pool:pool[r]=len(t);t.append(r)
 return pool[r]
def n(v):return mk('NUM',v)
F=n(1)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',n(v),b)
def R(a,b):return mk('R',n(a),n(b))
def neg(a):return I(a,F)
def And(a,b):return neg(I(a,neg(b)))
def D(v):return Q(2,I(R(1,2),R(v,2)))
def AD(v,b):return Q(v,I(D(v),b))
def ED(v,b):return neg(Q(v,neg(And(D(v),b))))
def reader(c):
 @lru_cache(None)
 def at(i):
  assert type(i)is int and 0<=i<len(c['terms']);r=c['terms'][i]
  if r[0]=='NUM':return n(r[1])
  assert r[0]in['R','I','Q']and all(type(j)is int and 0<=j<i for j in r[1:]);return mk(r[0],at(r[1]),at(r[2]))
 return at
rr={k:reader(c)for k,c in docs.items()}
def imp(j):assert t[j][0]=='I';return t[j][1:]
def both(j):a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
def ad(j,v):r=t[j];assert r[0]=='Q'and r[1]==n(v);d,b=imp(r[2]);assert d==D(v);return d,b
def ed(j,v):
 q,f=imp(j);assert f==F and t[q][0]=='Q'and t[q][1]==n(v);b,f=imp(t[q][2]);assert f==F;d,b=both(b);assert d==D(v);return d,b
def raw_ed(j,v):
 q,f=imp(j);assert f==F and t[q][0]=='Q'and t[q][1]==n(v);b,f=imp(t[q][2]);assert f==F;return both(b)
@lru_cache(None)
def fv(j):
 r=t[j]
 if r[0]=='NUM':assert j==F;return frozenset()
 if r[0]=='R':return frozenset(t[x][1]for x in r[1:])
 if r[0]=='I':return fv(r[1])|fv(r[2])
 return fv(r[2])-{t[r[1]][1]}
@lru_cache(None)
def labs(j):
 r=t[j]
 if r[0]=='NUM':return frozenset()
 if r[0]=='R':return frozenset(t[x][1]for x in r[1:])
 if r[0]=='I':return labs(r[1])|labs(r[2])
 return labs(r[2])|{t[r[1]][1]}
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in fv(j):return j
 r=t[j]
 if r[0]=='R':return R(*[b if t[x][1]==a else t[x][1]for x in r[1:]])
 if r[0]=='I':return I(sub(r[1],a,b),sub(r[2],a,b))
 v=t[r[1]][1];assert v!=a and v!=b,'capture must be separately paid/reconstructed';return Q(v,sub(r[2],a,b))
# Full original source ancestry, independently of producer helper code.
c=docs['C1'];r=next(s for s in c['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
_,j=imp(rr['C1'](r['output']));_,j=raw_ed(j,27);typed,_=raw_ed(j,28);_,j=both(typed);_,j=both(j);_,j=both(j);u1,_=both(j);assert u1==rr['C1'](18676)
_,h27=imp(rr['specialization'](docs['specialization']['output']));u2,_=imp(h27);assert u2==rr['specialization'](4047)
def getgamma(u,support):
 _,j=ad(u,40);_,j=ad(j,41);_,j=imp(j);_,j=imp(j);_,j=ed(j,42);_,j=ed(j,43);_,j=both(j);pt,_=both(j)
 _,j=ad(pt,17);_,j=ad(j,support);_,j=imp(j);_,p0=imp(j);_,rest=both(p0);gamma,_=both(rest);return pt,p0,gamma
pt1,p01,G0=getgamma(u1,21);pt2,p02,FINAL=getgamma(u2,20)
assert[pt1,p01,G0]==[rr['C1'](x)for x in[7457,7385,6649]]and[pt2,p02,FINAL]==[rr['specialization'](x)for x in[1111,1065,329]]
for key in['independent_raw_contract','independent_stage1_contract']:
 roots=docs[key]['roots'];names=('Gamma1Source','Gamma1Target')if key=='independent_raw_contract'else('Gamma1FullSourceClause','Gamma1FullSpecializedTargetClause')
 assert rr[key](roots[names[0]])==G0 and rr[key](roots[names[1]])==FINAL
_,j=ad(G0,20);_,j=ad(j,12);W20_12,O0=imp(j);_,S0=ed(O0,27)
ck=docs['independent_stage1_contract']['roots'];cr=rr['independent_stage1_contract']
assert S0==cr(ck['Gamma1Source'])and W20_12==cr(ck['Gamma1ParameterWellRetained'])
S1=cr(ck['Gamma1Target']);FILTER=cr(ck['Gamma1FilterFixed']);_,j=ed(S0,28);_,oldfilter=both(j);_,j=ed(S1,23);W27_23,newfilter=both(j)
assert oldfilter==newfilter==FILTER
# Confirm the filter has the exact negative parameter expression, including its App17 factor.
_,j=ad(FILTER,6);_,j=ad(j,7);fwd,back=both(j);outapp,condition=imp(fwd);assert imp(back)==(condition,outapp)
ambient,negative=both(condition);parameter,f=imp(negative);assert f==F and fv(ambient)=={1,6,7,17}and fv(parameter)=={1,6,7,20}
O1=ED(27,S1)
O2=ED(22,sub(S1,27,22));assert 22 not in labs(S1)and sub(O1,27,22)==O1 # bound row is not globally renamed
s2=docs['stage2'];assert rr['stage2'](s2['definitions']['SourceOutputExists27'])==O1 and rr['stage2'](s2['definitions']['TargetOutputExists22'])==O2
s1=docs['stage1'];assert rr['stage1'](s1['templates'][-1]['output'])==I(S0,S1)
assert rr['stage2'](s2['templates'][-1]['output'])==I(O1,O2)
# Context retains original two parameter domains and Well throughout the first two lifts.
def context(o):return AD(20,AD(12,I(W20_12,o)))
assert context(O0)==G0
G1=context(O1);G2=context(O2)
A3=I(D(12),I(W20_12,O2));assert 21 not in labs(A3)
B3=sub(A3,12,21);T3SOURCE=Q(12,A3);T3TARGET=Q(21,B3)
assert fv(T3SOURCE)==fv(T3TARGET)=={1,17,20}and sub(B3,21,12)==A3
G3=AD(20,T3TARGET);assert G2==AD(20,T3SOURCE)
A4=I(D(20),T3TARGET);assert 12 not in labs(A4)
B4=sub(A4,20,12);G4=Q(12,B4);assert G3==Q(20,A4)and G4==FINAL
assert all(fv(g)=={1,17}for g in[G0,G1,G2,G3,G4])
assert sub(ambient,20,12)==ambient and sub(negative,20,12)!=negative
assert 12 not in labs(O2) # support parameter occurs only in the typed antecedent
# Inspect literal existing native template signatures; no proof replay or theorem assumption.
ops=docs['ops'];byname={s['name']:s for s in ops['templates']}
expected={
 'composition':lambda a,b,c:['I',['I',a,b],['I',['I',b,c],['I',a,c]]],
 'k':lambda a,b:['I',a,['I',b,a]],
 'nativeS':lambda a,b,c:['I',['I',a,['I',b,c]],['I',['I',a,b],['I',a,c]]],
 'distribution':lambda a,b,x:['I',['Q',x,['I',a,b]],['I',['Q',x,a],['Q',x,b]]]}
def signature(s):
 params={p:i for i,p in enumerate(s['parameters'])}
 def at(i):
  if i in params:return '@'+str(params[i])
  r=ops['terms'][i]
  if r[0]=='NUM':return r[1]
  assert r[0]in['I','Q','R','E'];return[r[0],at(r[1]),at(r[2])]
 return at(s['output'])
coverage={}
for name,builder in expected.items():
 s=byname[name];params=['@'+str(i)for i in range(len(s['parameters']))]
 assert signature(s)==builder(*params)and s['guards']==s.get('disequalities',[])==[]
 coverage[name]={'parameters':len(params),'formula':signature(s),'guards':[],'disequalities':[],'actual_export_exists':True}
# These are source obligations, never asserted theorem roots.
roots={'OriginalGamma1_6649':G0,'UltimateGamma1_329':FINAL,'Stage1Source':S0,'Stage1Target':S1,'Stage1Required':I(S0,S1),'OriginalOutputExists27':O0,'Stage2SourceIntermediate':O1,'Stage2Target':O2,'LiftStage1UnderExists27Required':I(O0,O1),'LiftStage1AllOriginalGuardsRequired':I(G0,G1),'LiftStage2AllOriginalGuardsRequired':I(G1,G2),'OutputAlignedGamma1':G2,'OutputStagesCompositeRequired':I(G0,G2),'ParameterSupportStage3Source':T3SOURCE,'ParameterSupportStage3Target':T3TARGET,'ParameterSupportStage3Required':I(T3SOURCE,T3TARGET),'ParameterSupportStage3Body':A3,'ParameterSupportStage3TargetBody':B3,'ParameterSupportAlignedGamma1':G3,'LiftStage3UnderD20All20Required':I(G2,G3),'ParameterRowStage4Body':A4,'ParameterRowStage4TargetBody':B4,'ParameterRowStage4Required':I(G3,G4),'CompleteGamma1Required':I(G0,G4),'OriginalParameterWell20_12':W20_12,'FullNegativeFilterFixed27_20':FILTER,'PreservedOutsideApp17':ambient,'NegativeParameterApp20':negative}
negative_controls=[]
def equal(a,b):assert a==b
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative_controls.append(label)
 else:raise AssertionError(('bad source accepted',label))
reject('positive Gamma0 filter substituted',lambda:equal(FILTER,cr(ck['Gamma0FilterFixed'])))
reject('stage1 not enclosed under domain27',lambda:equal(O1,neg(Q(27,neg(S1)))))
reject('parameter Well omitted',lambda:equal(G1,AD(20,AD(12,O1))))
reject('stage2 changes inner support23 to28',lambda:equal(O2,ED(22,sub(S0,27,22))))
reject('support12 change attempted before row20 scope retained',lambda:equal(G3,AD(12,T3TARGET)))
reject('ultimate clause remains old parameter row20',lambda:equal(G3,FINAL))
reject('parameter row change before support12 freshening captures12',lambda:sub(I(D(20),T3SOURCE),20,12))
reject('wrong negative parameter App17',lambda:equal(negative,neg(ambient)))
# Export compact reachable formula DAG only.
serialized=[];memo={}
def put(j):
 if j in memo:return memo[j]
 r=t[j];row=list(r)if r[0]=='NUM'else[r[0],put(r[1]),put(r[2])]
 memo[j]=len(serialized);serialized.append(row);return memo[j]
packet={'format':'source-only-gamma1-next-step-formulas-v1','terms':serialized,'roots':{k:put(v)for k,v in roots.items()},'scope':'Exact source obligations only. No proof rows, axioms, theorem assumptions, or acceptance.'}
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(serialized)<50000
with(OUT/'next-step-formulas.json').open('xb')as f:f.write(raw)
report={'status':'SOURCE_ONLY_GAMMA1_NEXT_STEPS_PASS','utc':datetime.now(timezone.utc).isoformat(),'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'inputs':inputs,'formula_packet_sha256':hashlib.sha256(raw).hexdigest(),'formula_bytes':len(raw),'formula_terms':len(serialized),'exact_source_ancestry_rebuilt':True,'stage1_and_stage2_artifact_endpoints_match_source':True,'native_replays':0,'proof_generation':False,'stage2_acceptance_assumed':False,'sequence':[{'step':'L1','arrow':'O0 -> O1','operation':'Lift actual stage1 under D27 conjunction and Exists27','free':[1,17,20]},{'step':'C1','arrow':'G0 -> G1','operation':'Lift L1 under fixed Well20,12, D12/All12, D20/All20','free':[1,17]},{'step':'C2','arrow':'G1 -> G2','operation':'Lift actual stage2 under identical original parameter context; compose C1,C2','free':[1,17]},{'step':'A3','arrow':'Q12(A3) -> Q21(S(A3,12,21))','operation':'Paid local parameter-support change, then lift under D20/All20','free':[1,17,20],'source_body_labels':sorted(labs(A3)),'target21_absent':21 not in labs(A3),'capture_events':0},{'step':'A4','arrow':'Q20(A4) -> Q12(S(A4,20,12))','operation':'Paid outer parameter-row change; exact raw specialized329 reached','free':[1,17],'source_body_labels':sorted(labs(A4)),'target12_absent':12 not in labs(A4),'capture_events':0}],'smallest_next_paid_component':{'arrow':'O0 -> O1: ExD27(Stage1Source) -> ExD27(Stage1Target)','actual_required_parent':PINS['stage1'],'estimated_linked_rows':16,'requires_actual_parent_replay_and_independent_acceptance_before_landing':True},'existing_native_coverage':coverage,'lift_recipes':{'consequent_context':'p:X->Y; k(p,a) and nativeS(a,X,Y) produce (a->X)->(a->Y). Four CALL/MP rows.','negation':'composition(X,Y,F) applied to p produces notY->notX. Two CALL/MP rows.','conjunction_right':'Negation(p), consequent_context(D,Negation(p)), then Negation again produce (D AND X)->(D AND Y). Eight rows.','forall':'GEN v on closed p, then distribution(X,Y,v) and MP. Three rows.','exists':'Negation(p), forall lift v, Negation again produce Exists v X -> Exists v Y. Seven rows.','typed_exists':'conjunction_right(D(v),p), then exists(v,...). Fifteen rows beyond parent CALL.','original_parameter_context':'consequent_context(Well20,12), consequent_context(D12), forall12, consequent_context(D20), forall20. Eighteen rows beyond input proof.','composition':'Actual composition CALL plus two MP rows.','freshness':'These logical context lifts introduce no additional disequality guard; GEN must apply to actual closed proof rows. Binder changes remain separately paid native derivations, not renaming rules.'},'negative_controls':negative_controls,'seconds':time.monotonic()-START,'scope':'Source-only next-step plan. No enclosing certificate produced. No source obligation is assumed as theorem; no stage2 acceptance inferred. Stage1/stage2 and prior artifacts remain unchanged. No full Gamma1/P0/PT/U/kernel claim.'}
assert time.monotonic()-START<25
with(OUT/'next-step-plan.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in['status','reader_sha256','formula_packet_sha256','formula_bytes','formula_terms','seconds','negative_controls']},indent=2))
