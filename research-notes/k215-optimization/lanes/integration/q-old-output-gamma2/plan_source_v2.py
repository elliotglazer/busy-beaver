"""Source-only reverse old-output Gamma2 plan, with explicit row22 collision audit."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,time
START=time.monotonic();SELF=Path(__file__).resolve();OUT=SELF.parent;W=OUT.parents[2]
PINS={
 'C1':('lanes/k-schema/viable-alternative/native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'specialization':('lanes/equality-seed/full-q-n-calculus/native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'independent_formulas':('lanes/integration/q-old-output-pt-source-review/required-formulas.json','31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'),
 'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
inputs={};docs={}
for k,(p,h)in PINS.items():
 raw=(W/p).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==h
 docs[k]=json.loads(raw);assert len(docs[k].get('terms',[]))<50000
 inputs[k]={'path':p,'sha256':h,'bytes':len(raw),'terms':len(docs[k].get('terms',[]))}
t=[];pool={}
def mk(*r):
 if r not in pool:pool[r]=len(t);t.append(r)
 return pool[r]
def N(v):return mk('NUM',v)
F=N(1)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',N(v),b)
def R(a,b):return mk('R',N(a),N(b))
def neg(a):return I(a,F)
def And(a,b):return neg(I(a,neg(b)))
def Or(a,b):return I(neg(a),b)
def Iff(a,b):return And(I(a,b),I(b,a))
def D(v):return Q(2,I(R(1,2),R(v,2)))
def AD(v,b):return Q(v,I(D(v),b))
def ED(v,b):return neg(Q(v,neg(And(D(v),b))))
def reader(c):
 @lru_cache(None)
 def at(j):
  assert type(j)is int and 0<=j<len(c['terms']);r=c['terms'][j]
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0;return N(r[1])
  assert r[0]in['I','Q','R']and len(r)==3 and all(type(x)is int and 0<=x<j for x in r[1:]);return mk(r[0],at(r[1]),at(r[2]))
 return at
rr={k:reader(c)for k,c in docs.items()}
def imp(j):assert t[j][0]=='I';return t[j][1:]
def both(j):a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
def ad(j,v):assert t[j][0]=='Q'and t[j][1]==N(v);return imp(t[j][2])
def rawed(j,v):q,f=imp(j);assert f==F and t[q][0]=='Q'and t[q][1]==N(v);b,f=imp(t[q][2]);assert f==F;return both(b)
def ed(j,v):d,b=rawed(j,v);assert d==D(v);return d,b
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
 v=t[r[1]][1];assert v!=a and v!=b,'capture would require additional paid freshening';return Q(v,sub(r[2],a,b))
def safe_q_body(body,a,b):assert b not in(fv(body)-{a});return Q(b,sub(body,a,b))
# Actual full source ancestry, not numbered leaf labels as authority.
c=docs['C1'];root=next(s for s in c['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
_,j=imp(rr['C1'](root['output']));_,j=rawed(j,27);typed,_=rawed(j,28);_,j=both(typed);_,j=both(j);_,j=both(j);u1,_=both(j);assert u1==rr['C1'](18676)
_,h27=imp(rr['specialization'](docs['specialization']['output']));u2,_=imp(h27);assert u2==rr['specialization'](4047)
def clause2(u,support):
 _,j=ad(u,40);_,j=ad(j,41);_,j=imp(j);_,j=imp(j);_,j=ed(j,42);_,j=ed(j,43);_,j=both(j);pt,_=both(j)
 _,j=ad(pt,17);_,j=ad(j,support);_,j=imp(j);_,p0=imp(j);_,tail=both(p0);_,tail=both(tail);gamma,_=both(tail);return pt,p0,gamma
pt1,p01,SOURCE=clause2(u1,21);pt2,p02,TARGET=clause2(u2,20)
assert[pt1,p01,SOURCE]==[rr['C1'](x)for x in[7457,7385,6716]]and[pt2,p02,TARGET]==[rr['specialization'](x)for x in[1111,1065,396]]
roots=docs['independent_formulas']['roots'];assert SOURCE==rr['independent_formulas'](roots['Gamma2Source'])and TARGET==rr['independent_formulas'](roots['Gamma2Target'])and I(SOURCE,TARGET)==rr['independent_formulas'](roots['Gamma2RequiredArrow'])
# Fully expanded definitions: fixed old Nb100, typed Pair/App/Well, both parameters.
@lru_cache(None)
def Nb(x,y):return And(Q(100,Iff(R(x,100),R(y,100))),Q(100,Iff(R(100,x),R(100,y))))
def Sing(x,s):return AD(10,Iff(R(s,10),Nb(10,x)))
def Dbl(x,y,s):return AD(10,Iff(R(s,10),Or(Nb(10,x),Nb(10,y))))
@lru_cache(None)
def Pair(x,y,p):return ED(8,ED(9,And(Sing(x,8),And(Dbl(x,y,9),Dbl(8,9,p)))))
@lru_cache(None)
def App(r,x,y):return ED(5,And(R(r,5),Pair(x,y,5)))
@lru_cache(None)
def Well(r,s):return AD(5,AD(6,AD(7,I(And(R(r,5),Pair(6,7,5)),And(R(s,6),R(s,7))))))
def Filter(r,a,b):return AD(6,AD(7,Iff(App(r,6,7),And(App(17,6,7),Or(App(a,6,7),App(b,6,7))))))
def Output(r,s,a,b):return ED(r,ED(s,And(Well(r,s),Filter(r,a,b))))
def Second(a,b,bs,r,s):return AD(b,AD(bs,I(Well(b,bs),Output(r,s,a,b))))
def Full(a,ass,b,bs,r,s):return AD(a,AD(ass,I(Well(a,ass),Second(a,b,bs,r,s))))
assert SOURCE==Full(20,12,22,31,27,28)and TARGET==Full(12,21,3,14,22,23)
d20,j=ad(SOURCE,20);d12,j=ad(j,12);wa,j=imp(j);d22,j=ad(j,22);d31,j=ad(j,31);wb,o0=imp(j);d27,s0=ed(o0,27);d28,j=ed(s0,28);wo,f0=both(j)
assert[d20,d12,wa,d22,d31,wb,d27,d28,wo,f0]==[D(20),D(12),Well(20,12),D(22),D(31),Well(22,31),D(27),D(28),Well(27,28),Filter(27,20,22)]
# Smallest useful component: output support only, with row22 still the second parameter.
s1=ED(23,And(Well(27,23),Filter(27,20,22)));S1=I(s0,s1)
a1=t[imp(s0)[0]][2];b1=t[imp(s1)[0]][2]
assert 23 not in labs(a1)and sub(a1,28,23)==b1 and fv(s0)==fv(s1)=={1,17,20,22,27}
G=[SOURCE,Full(20,12,22,31,27,23),Full(20,12,3,31,27,23),Full(20,12,3,31,22,23),Full(20,12,3,14,22,23),Full(20,21,3,14,22,23),TARGET]
assert all(fv(g)=={1,17}for g in G)
# Row22 collision is real: it is free in the output quantifier's body.
output_before=Output(27,23,20,22);output_body_before=t[imp(output_before)[0]][2]
assert fv(output_body_before)=={1,17,20,22,27}and 22 in fv(output_body_before)-{27}
unsafe=neg(Q(22,sub(output_body_before,27,22)))
assert fv(output_before)=={1,17,20,22}and fv(unsafe)=={1,17,20}
# Safe order: change second-parameter row22->3 before output-row27->22.
a2=I(D(22),AD(31,I(Well(22,31),Output(27,23,20,22))))
b2=sub(a2,22,3);p2=Q(22,a2);q2=Q(3,b2)
assert 3 not in labs(a2)and q2==Second(20,3,31,27,23)and p2==Second(20,22,31,27,23)
assert fv(p2)==fv(q2)=={1,17,20}
p3=Output(27,23,20,3);q3=Output(22,23,20,3);a3=t[imp(p3)[0]][2];b3=t[imp(q3)[0]][2]
assert 22 not in labs(a3)and sub(a3,27,22)==b3 and fv(p3)==fv(q3)=={1,3,17,20}
a4=I(D(31),I(Well(3,31),Output(22,23,20,3)));b4=sub(a4,31,14);p4=Q(31,a4);q4=Q(14,b4)
assert 14 not in labs(a4)and q4==AD(14,I(Well(3,14),Output(22,23,20,3)))and fv(p4)==fv(q4)=={1,3,17,20}
a5=I(D(12),I(Well(20,12),Second(20,3,14,22,23)));b5=sub(a5,12,21);p5=Q(12,a5);q5=Q(21,b5)
assert 21 not in labs(a5)and fv(p5)==fv(q5)=={1,17,20}
a6=t[G[5]][2];b6=sub(a6,20,12);assert 12 not in labs(a6)and Q(12,b6)==TARGET
# Every contextual boundary is literal, including second-parameter Well/domain nesting.
ctxA=lambda x:AD(20,AD(12,I(Well(20,12),x)))
ctxB=lambda x:AD(3,AD(31,I(Well(3,31),x)))
ctxB_original=lambda x:AD(22,AD(31,I(Well(22,31),x)))
assert G[0]==ctxA(ctxB_original(ED(27,s0)))and G[1]==ctxA(ctxB_original(ED(27,s1)))
assert G[1]==ctxA(p2)and G[2]==ctxA(q2)
assert G[2]==ctxA(ctxB(p3))and G[3]==ctxA(ctxB(q3))
assert G[3]==ctxA(AD(3,p4))and G[4]==ctxA(AD(3,q4))
assert G[4]==AD(20,p5)and G[5]==AD(20,q5)
local=[S1,I(p2,q2),I(p3,q3),I(p4,q4),I(p5,q5),I(G[5],G[6])]
source_bodies=[a1,a2,a3,a4,a5,a6];renamings=[(28,23),(22,3),(27,22),(31,14),(12,21),(20,12)]
assert all(y not in labs(b)for b,(x,y)in zip(source_bodies,renamings))
# Match exact generic library exports needed for typed contextual lifting, without replay.
ops=docs['ops'];schemas={s['name']:s for s in ops['templates']}
expected={'composition':lambda a,b,c:['I',['I',a,b],['I',['I',b,c],['I',a,c]]],'k':lambda a,b:['I',a,['I',b,a]],'nativeS':lambda a,b,c:['I',['I',a,['I',b,c]],['I',['I',a,b],['I',a,c]]],'distribution':lambda a,b,x:['I',['Q',x,['I',a,b]],['I',['Q',x,a],['Q',x,b]]]}
coverage={}
for name,make in expected.items():
 s=schemas[name];parameters={j:'@'+str(i)for i,j in enumerate(s['parameters'])}
 def syntax(j):
  if j in parameters:return parameters[j]
  r=ops['terms'][j];return r[1]if r[0]=='NUM'else[r[0],syntax(r[1]),syntax(r[2])]
 assert s['guards']==s.get('disequalities',[])==[]and syntax(s['output'])==make(*parameters.values())
 coverage[name]={'literal_signature_checked':True,'guards':[],'disequalities':[]}
negative=[]
def equal(a,b):assert a==b
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError('bad source accepted '+label)
reject('output27->22 before parameter22 moved',lambda:safe_q_body(output_body_before,27,22))
reject('unsafe output rename preserves free parameters',lambda:equal(fv(output_before),fv(unsafe)))
reject('Gamma3 AND substituted for Gamma2 OR',lambda:equal(f0,AD(6,AD(7,Iff(App(27,6,7),And(App(17,6,7),And(App(20,6,7),App(22,6,7))))))))
reject('outside App17 omitted',lambda:equal(f0,AD(6,AD(7,Iff(App(27,6,7),Or(App(20,6,7),App(22,6,7)))))))
reject('second relation parameter Well omitted',lambda:equal(SOURCE,AD(20,AD(12,I(Well(20,12),AD(22,AD(31,o0)))))))
reject('first relation parameter Well omitted',lambda:equal(SOURCE,AD(20,AD(12,Second(20,22,31,27,28)))))
reject('inner support target omits domain23',lambda:equal(s1,neg(Q(23,neg(And(Well(27,23),Filter(27,20,22)))))))
reject('parameter22 incorrectly treated as absent from output',lambda:equal(sub(output_before,22,3),output_before))
reject('second parameter source accidentally already3',lambda:equal(SOURCE,Full(20,12,3,31,27,28)))
reject('final target keeps first row20',lambda:equal(G[5],TARGET))
reject('first parameter row changed before support12 freshened',lambda:safe_q_body(t[G[4]][2],20,12))
reject('output support accidentally31',lambda:equal(G[3],Full(20,12,3,31,22,31)))
# Save compact full formulas only; none is a proof or assumed theorem.
forms={'RawGamma2Source6716':SOURCE,'RawGamma2Target396':TARGET,'CompleteGamma2Required':I(SOURCE,TARGET),'OriginalFullUnionFilter':f0,'OriginalFirstParameterWell':wa,'OriginalSecondParameterWell':wb,'OriginalOutputWell':wo,'SmallestSupportSource':s0,'SmallestSupportTarget':s1,'SmallestSupportRequired':S1,'UnsafeEarlyOutputRename':unsafe,'OriginalOutputBeforeParameterRename':output_before,'SourceOutputBodyBeforeParameterRename':output_body_before}
for k,g in enumerate(G):forms['WholeIntermediate'+str(k)]=g
for i,(arrow,body)in enumerate(zip(local,source_bodies),1):forms['LocalStage'+str(i)+'Required']=arrow;forms['LocalStage'+str(i)+'SourceBody']=body
serialized=[];mapping={}
def put(j):
 if j in mapping:return mapping[j]
 r=t[j];z=list(r)if r[0]=='NUM'else[r[0],put(r[1]),put(r[2])];mapping[j]=len(serialized);serialized.append(z);return mapping[j]
packet={'format':'source-only-old-output-gamma2-plan-formulas-v1','terms':serialized,'roots':{k:put(v)for k,v in forms.items()},'scope':'Complete source obligations and one explicitly invalid candidate for a negative control. No formula is asserted as a theorem or proof premise.'}
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(serialized)<50000
if(OUT/'source-formulas.json').exists():assert(OUT/'source-formulas.json').read_bytes()==raw
else:
 with(OUT/'source-formulas.json').open('xb')as f:f.write(raw)
steps=[]
meaning=['output support28->23','second parameter row22->3','output row27->22 after parameter moved','second parameter support31->14','first parameter support12->21','first parameter row20->12']
lifts=['D27/Exists27, then original second-parameter Well22,31/D31/All31/D22/All22 and first-parameter Well20,12/D12/All12/D20/All20','first-parameter Well20,12/D12/All12/D20/All20','renamed second-parameter Well3,31/D31/All31/D3/All3 and original first-parameter context','D3/All3 then original first-parameter context','D20/All20','none; exact final target396']
for k,(arrow,body,(a,b))in enumerate(zip(local,source_bodies,renamings),1):
 x,y=imp(arrow);steps.append({'step':k,'meaning':meaning[k-1],'binder_change':[a,b],'local_free_labels':sorted(fv(x)),'same_free_labels':fv(x)==fv(y),'source_body_labels':sorted(labs(body)),'target_absent_from_all_source_body_labels':b not in labs(body),'capture_events':0,'required_context_lift':lifts[k-1],'whole_stage':['WholeIntermediate'+str(k-1),'WholeIntermediate'+str(k)]})
report={'status':'SOURCE_ONLY_GAMMA2_PLAN_PASS','utc':datetime.now(timezone.utc).isoformat(),'reader_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'inputs':inputs,'source_positions':{'C1_U':18676,'C1_PT':7457,'C1_P0':7385,'C1_Gamma2':6716,'specialized_U':4047,'specialized_PT':1111,'specialized_P0':1065,'specialized_Gamma2':396},'full_expanded_grammar_matches_raw':True,'free_labels':[1,17],'source_parameter_pairs':[[20,12],[22,31]],'target_parameter_pairs':[[12,21],[3,14]],'source_output_pair':[27,28],'target_output_pair':[22,23],'filter':'App(output,x,y) iff App17(x,y) AND (NOT AppA(x,y) -> AppB(x,y))','members':[6,7],'domain_probe':2,'neighborhood_probe':100,'App_pair_witness':5,'pair_components':[8,9],'membership_binder':10,'collision_audit':{'parameter22_is_free_in_original_output_body':True,'original_output_body_free':sorted(fv(output_body_before)),'early_output27_to22_rejected':True,'early_rename_loses_free22':True,'safe_remedy':'Pay second-parameter row22->3 before output-row27->22. Do not globally rename all22 labels.','later_output_target22_absent':22 not in labs(a3)},'safe_sequence':steps,'smallest_next_paid_component':{'arrow':'ExD28(Well27,28 AND F27,20,22)->ExD23(Well27,23 AND same F)','free_labels':[1,17,20,22,27],'both_parameter_contexts_retained_by_later_lifts':True,'method':'Paid reverse forall Alpha on the full negated typed body, then paid contraposition, as actual native rows. No alpha axiom.','source_body_target23_absent':True},'generic_lift_library':coverage,'native_replays':0,'proof_generation':False,'negative_controls':negative,'formula_packet_sha256':hashlib.sha256(raw).hexdigest(),'formula_terms':len(serialized),'formula_bytes':len(raw),'seconds':time.monotonic()-START,'preparation':'One read-only inspection typo was corrected before this source run; no artifact or proof was generated by that failed inspection.','scope':'Source-only six-step plan and collision audit. No full or partial Gamma2 native certificate, no acceptance, and no P0/PT/U/C1, machine or kernel claim. Gamma1 remains unchanged.'}
assert time.monotonic()-START<25
with(OUT/'source-plan-v2.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in['status','reader_sha256','formula_packet_sha256','formula_terms','formula_bytes','seconds','collision_audit','negative_controls']},indent=2))
