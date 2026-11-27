"""Bounded Gamma2 output row27->22 after second parameter moved to3."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time,threading,os
START=time.monotonic();SELF=Path(__file__).resolve();OUT=SELF.parent;W=OUT.parents[2]
watchdog=threading.Timer(20,lambda:os._exit(124));watchdog.daemon=True;watchdog.start()
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';inputs={}
def read(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 inputs[p.relative_to(W).as_posix()]={'sha256':pin,'bytes':len(raw)};return raw
WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
w=json.loads(read(K/'native-c1-whole-witness-coordinate-certificate.json',WP));sp=json.loads(read(E/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP))
req=json.loads(read(W/'lanes/integration/q-old-output-pt-source-review/required-formulas.json','31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'))
for d in[w,sp,req]:assert len(d['terms'])<50000
# Literal formula parser with shared tuple subterms, no proof labels as premises.
def parse(c,j):
 @lru_cache(None)
 def go(k):
  r=c['terms'][k]
  if r[0]=='NUM':assert r==['NUM',1];return('F',)
  if r[0]=='R':assert all(c['terms'][n][0]=='NUM'for n in r[1:]);return('R',*(c['terms'][n][1]for n in r[1:]))
  if r[0]=='Q':assert c['terms'][r[1]][0]=='NUM';return('Q',c['terms'][r[1]][1],go(r[2]))
  assert r[0]=='I';return('I',go(r[1]),go(r[2]))
 return go(j)
def raw_ops(c):
 t=c['terms'];false=t.index(['NUM',1])
 def imp(j):assert t[j][0]=='I';return t[j][1:]
 def both(j):a,f=imp(j);assert f==false;a,b=imp(a);b,f=imp(b);assert f==false;return a,b
 def ad(j,v):assert t[j][0]=='Q'and t[t[j][1]]==['NUM',v];return imp(t[j][2])
 def ed(j,v):
  q,f=imp(j);assert f==false and t[q][0]=='Q'and t[t[q][1]]==['NUM',v];b,f=imp(t[q][2]);assert f==false;return both(b)
 return imp,both,ad,ed
wi,wb,wa,we=raw_ops(w);si,sb,sa,se=raw_ops(sp)
r=next(r for r in w['templates']if r['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
_,j=wi(r['output']);_,j=we(j,27);typed,_=we(j,28);_,j=wb(typed);_,j=wb(j);_,j=wb(j);old1,_=wb(j);assert old1==18676
_,H27=si(sp['output']);old2,_=si(H27);assert old2==4047
def outputpt(u,imp,both,ad,ed):
 _,j=ad(u,40);_,j=ad(j,41);_,j=imp(j);_,j=imp(j);_,j=ed(j,42);_,j=ed(j,43);_,j=both(j);pt,_=both(j);return pt
pt1=outputpt(old1,wi,wb,wa,we);pt2=outputpt(old2,si,sb,sa,se);assert(pt1,pt2)==(7457,1111)
def p0(pt,s,imp,ad):
 _,j=ad(pt,17);_,j=ad(j,s);_,j=imp(j);_,j=imp(j);return j
p01=p0(pt1,21,wi,wa);p02=p0(pt2,20,si,sa);assert(p01,p02)==(7385,1065)
_,tail=wb(p01);_,tail=wb(tail);g1,_=wb(tail)
_,tail=sb(p02);_,tail=sb(tail);g2,_=sb(tail);assert(g1,g2)==(6716,396)
_,j=wa(g1,20);_,j=wa(j,12);pw,j=wi(j);_,j=wa(j,22);_,j=wa(j,31);pw2,out=wi(j)
d27,stage1=we(out,27);d28,matrix=we(stage1,28);well,filterid=wb(matrix)
assert(out,stage1,pw,pw2,filterid)==(6706,6700,6540,6672,6691)
# Independently construct the full old grammar, including both parameter Wells and the union.
ff=('F',)
def ii(a,b):return('I',a,b)
def qq(v,b):return('Q',v,b)
def rr(a,b):return('R',a,b)
def nn(a):return ii(a,ff)
def aa(a,b):return nn(ii(a,nn(b)))
def equiv(a,b):return aa(ii(a,b),ii(b,a))
def dd(v):return qq(2,ii(rr(1,2),rr(v,2)))
def ad(v,b):return qq(v,ii(dd(v),b))
def ed(v,b):return nn(qq(v,nn(aa(dd(v),b))))
@lru_cache(None)
def nb(x,y):return aa(qq(100,equiv(rr(x,100),rr(y,100))),qq(100,equiv(rr(100,x),rr(100,y))))
def sing(x,s):return ad(10,equiv(rr(s,10),nb(10,x)))
def dbl(x,y,s):return ad(10,equiv(rr(s,10),ii(nn(nb(10,x)),nb(10,y))))
@lru_cache(None)
def pr(x,y,p):return ed(8,ed(9,aa(sing(x,8),aa(dbl(x,y,9),dbl(8,9,p)))))
@lru_cache(None)
def app(r,x,y):return ed(5,aa(rr(r,5),pr(x,y,5)))
@lru_cache(None)
def wf(r,s):return ad(5,ad(6,ad(7,ii(aa(rr(r,5),pr(6,7,5)),aa(rr(s,6),rr(s,7))))))
def filt(r,a,b):return ad(6,ad(7,equiv(app(r,6,7),aa(app(17,6,7),ii(nn(app(a,6,7)),app(b,6,7))))))
def output(r,s,a,b):return ed(r,ed(s,aa(wf(r,s),filt(r,a,b))))
def whole(a,ass,b,bs,r,s):return ad(a,ad(ass,ii(wf(a,ass),ad(b,ad(bs,ii(wf(b,bs),output(r,s,a,b)))))))
ORIGFILT=filt(27,20,22);FILT=filt(27,20,3)
SSRC=ed(28,aa(wf(27,28),ORIGFILT));STGT=ed(23,aa(wf(27,23),ORIGFILT))
SRC=output(27,23,20,3);TGT=output(22,23,20,3);GOAL=ii(SRC,TGT)
G1=whole(20,12,22,31,27,28);G2=whole(12,21,3,14,22,23)
assert parse(w,g1)==G1 and parse(sp,g2)==G2 and parse(w,stage1)==SSRC
assert parse(w,pw)==wf(20,12)and parse(w,pw2)==wf(22,31)
assert parse(w,d27)==dd(27)and parse(w,d28)==dd(28)and parse(w,well)==wf(27,28)and parse(w,filterid)==ORIGFILT
assert parse(req,req['roots']['Gamma2Source'])==G1 and parse(req,req['roots']['Gamma2Target'])==G2
assert parse(req,req['roots']['Gamma3Source'])!=G1
plan=json.loads(read(OUT/'source-formulas.json','dffc6902e5ccc778bbc5aa40575011fd28e6f4c2663120a75f9fe6931e49206f'))
assert parse(plan,plan['roots']['SmallestSupportSource'])==SSRC and parse(plan,plan['roots']['SmallestSupportTarget'])==STGT
assert parse(plan,plan['roots']['LocalStage3Required'])==GOAL and parse(plan,plan['roots']['LocalStage3SourceBody'])==SRC[1][2]
assert parse(plan,plan['roots']['WholeIntermediate2'])==whole(20,12,3,31,27,23)
assert parse(plan,plan['roots']['WholeIntermediate3'])==whole(20,12,3,31,22,23)
# The exact actual stage2 output subformula is syntax, not a theorem premise.
s2=json.loads(read(OUT/'native-old-output-gamma2-second-parameter-row-certificate.json','c5229a1169975c53d04146391c99219ddc39342850e8993d12e4106aa9996816'))
assert parse(s2,s2['definitions']['TargetOutput27_23'])==SRC
assert parse(s2,s2['definitions']['TargetSecondParameter3'])==ad(3,ad(31,ii(wf(3,31),SRC)))
# Load only pinned compiler definitions/prefix, excluding all old production work.
seed=E/'build_native_c2_gamma1_outer_alpha.py';src=read(seed,'b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78').decode('utf-8-sig')
for p,pin in[(M/'native-atom-alpha.py','903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'),(K/'build_native_recursive_example.py','03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'),(M/'build-native-empty-row-supported-well.py','560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'),(K/'build_native_actual_c2_constant_edge.py','ad1034463d7b92b37c50ee87891ea31c155fcc04196c5c1e8ace48b57ad63495')]:read(p,pin)
api={'__file__':str(seed)};assert src.count('source=load(')==1;exec(compile(src.split('source=load(')[0],str(seed),'exec'),api)
assert api['PIN']==BP
terms=api['terms'];nodes=api['nodes'];prefix=api['prefix'];base=api['base'];enc=api['enc'];subst=api['subst'];fv=api['fv'];labs=api['labs'];I=api['I']
oldmark=api['mark']
def mark(label):assert time.monotonic()-START<12 and len(terms)<48000 and len(nodes)<45000;oldmark(label)
api['mark']=mark
A=SRC[1][2];B=TGT[1][2];assert SRC==nn(qq(27,A))and TGT==nn(qq(22,B))
assert 22 not in labs(A)and subst(A,27,22)==B and subst(B,22,27)==A
assert fv(SRC)==fv(TGT)=={1,3,17,20}
assert subst(FILT,27,22)==filt(22,20,3)and subst(wf(27,23),27,22)==wf(22,23)
assert 27 not in labs(wf(3,31))and 22 not in labs(wf(3,31))
# The original unrelocated parameter22 would violate this Alpha precondition.
unsafe_body=output(27,23,20,22)[1][2];assert 22 in fv(unsafe_body)-{27}
started=time.monotonic();forward,reverse=api['Alpha'](A,27,22)
assert nodes[reverse][2]==I(enc(qq(22,B)),enc(qq(27,A)))
proof=api['contra'](reverse);assert nodes[proof][2]==I(enc(SRC),enc(TGT))and not nodes[proof][3]
NAME='oldOutputGamma2OutputRow27To22AfterParameter3';required=sorted(api['required'](proof))
assert all(terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]for a,b in required)
new=api['export'](NAME,(),proof,[list(x)for x in required]);assert len(new['proof'])<22000
DEFS={'OriginalGamma2_6716':G1,'UltimateGamma2_396':G2,'SourceOutputExists27':SRC,'TargetOutputExists22':TGT,'SourceNegatedTypedBody':A,'TargetNegatedTypedBody':B,'SourceFullUnionFilter':FILT,'TargetFullUnionFilter':filt(22,20,3),'OriginalFullUnionFilter':ORIGFILT,'RetainedFirstParameterWell20_12':wf(20,12),'RetainedSecondParameterWell3_31':wf(3,31),'SourceOutputWell27_23':wf(27,23),'TargetOutputWell22_23':wf(22,23),'SourceDomain27':dd(27),'TargetDomain22':dd(22),'RetainedDomain23':dd(23),'UnsafeSourceWithParameter22':output(27,23,20,22)}
cert={**base,'format':'native-old-output-gamma2-output-row27-to22-after-parameter3-v1','templates':prefix['templates']+[new],'roots':[NAME],'parent_certificate_sha256':BP,'parent_files':{'native97':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'},'source_pins':{'C1_witness':WP,'specialization':SP,'independent_required_formulas':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168','Gamma2_source_plan':'dffc6902e5ccc778bbc5aa40575011fd28e6f4c2663120a75f9fe6931e49206f','stage2_syntax':'c5229a1169975c53d04146391c99219ddc39342850e8993d12e4106aa9996816'},'source_positions':{'C1_U':old1,'specialized_U':old2,'C1_PT':pt1,'specialized_PT':pt2,'C1_P0':p01,'specialized_P0':p02,'C1_Gamma2':g1,'specialized_Gamma2':g2,'first_parameter_Well':pw,'second_parameter_Well':pw2,'C1_output_exists27':out,'source_inner_exists28':stage1,'source_inner_domain28':d28,'source_output_well':well,'source_full_union_filter':filterid},'definitions':{k:enc(v)for k,v in DEFS.items()},'meaning':'Standalone paid Gamma2 ExD27 ExD23(Well27,23 AND full filter27,20,3)->ExD22 ExD23(Well22,23 AND full filter22,20,3). Free labels1,3,17,20. Parameter3 is already moved, so22 is absent from all source body labels; original parameter22 would collide. Actual stage2 read as syntax only, no stage2 theorem assumed. Both parameter contexts reconstructed from raw source and held outside this local arrow. No enclosing Gamma2/P0/PT/U composition, kernel or machine claim.'}
cert['terms']=copy.deepcopy(terms);assert len(cert['terms'])<50000
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576;construction=time.monotonic()-started
# Native source-pinned replay, independently authored semantics.
checker=M/'check-native-library-q218.py';code=read(checker,'b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750').decode('utf-8-sig')
for p,pin in[(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')]:read(p,pin)
setup=[]
for st in ast.parse(code).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
def check_source(c):
 assert c['format']==cert['format']and c['source_pins']==cert['source_pins']and c['source_positions']==cert['source_positions']
 assert c['parent_certificate_sha256']==BP and c['parent_files']==cert['parent_files']and c['source_pin']==base['source_pin']
 assert len(c['templates'])==98 and c['templates'][:97]==prefix['templates']and c['terms'][:len(prefix['terms'])]==prefix['terms']
 assert c['roots']==[NAME]and {k:parse(c,v)for k,v in c['definitions'].items()}==DEFS
 r=c['templates'][-1];assert r['name']==NAME and r['parameters']==r['guards']==[]and parse(c,r['output'])==GOAL
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 return True
check_source(cert)
file=OUT/'native-old-output-gamma2-output-row-certificate.json'
with file.open('xb')as f:f.write(raw)
saved=json.loads(file.read_bytes());check_source(saved);t=time.monotonic();done,_,_,counts=replay(saved);replay_seconds=time.monotonic()-t
seen=set();todo=[(NAME,new['endpoint'])]
while todo:
 n,j=todo.pop()
 if(n,j)in seen:continue
 seen.add((n,j));r=done[n]['proof'][j];k=r['rule'];a=r['args']
 if k=='CALL':todo.append((a[0],done[a[0]]['endpoint']))
 elif k=='MP':todo.extend((n,i)for i in a)
 elif k=='GEN':todo.append((n,a[1]))
 else:assert k in['R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218']
assert {j for n,j in seen if n==NAME}==set(range(len(new['proof'])))
negatives=[]
def put(c,a):j=enc(a);c['terms']=copy.deepcopy(terms);return j
def reject(label,edit,source=False):
 assert time.monotonic()-START<18
 c=copy.deepcopy(saved);edit(c)
 try:check_source(c)if source else replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negatives.append(label)
 else:raise AssertionError('corruption accepted: '+label)
reject('omitted literal guard',lambda c:c['templates'][-1]['disequalities'].pop(len(required)//2))
reject('unpaid ALPHA',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'))
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
reject('future MP',lambda c:next(r for r in c['templates'][-1]['proof']if r['rule']=='MP')['args'].__setitem__(0,len(new['proof'])))
reject('wrong existential direction',lambda c:c['templates'][-1].__setitem__('output',put(c,ii(TGT,SRC))))
reject('unconditional target',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['TargetOutputExists22']))
conjunction=ad(6,ad(7,equiv(app(22,6,7),aa(app(17,6,7),aa(app(20,6,7),app(3,6,7))))))
reject('Gamma3 conjunction replaces Gamma2 union',lambda c:c['definitions'].__setitem__('TargetFullUnionFilter',put(c,conjunction)),True)
lost=ad(6,ad(7,equiv(app(22,6,7),ii(nn(app(20,6,7)),app(3,6,7)))))
reject('outside App17 factor omitted',lambda c:c['definitions'].__setitem__('TargetFullUnionFilter',put(c,lost)),True)
reject('parameter22 had not been moved',lambda c:c['definitions'].__setitem__('SourceOutputExists27',c['definitions']['UnsafeSourceWithParameter22']),True)
reject('target output27 was not changed',lambda c:c['definitions'].__setitem__('TargetFullUnionFilter',c['definitions']['SourceFullUnionFilter']),True)
reject('first parameter20 changed prematurely to12',lambda c:c['definitions'].__setitem__('TargetFullUnionFilter',put(c,filt(22,12,3))),True)
reject('second parameter3 changed to22',lambda c:c['definitions'].__setitem__('TargetFullUnionFilter',put(c,filt(22,20,22))),True)
omitted_domain22=nn(qq(22,nn(ed(23,aa(wf(22,23),filt(22,20,3))))))
reject('target D22 dropped',lambda c:c['definitions'].__setitem__('TargetOutputExists22',put(c,omitted_domain22)),True)
reject('Well target retains output27',lambda c:c['definitions'].__setitem__('TargetOutputWell22_23',c['definitions']['SourceOutputWell27_23']),True)
reject('output support returns to28',lambda c:c['definitions'].__setitem__('TargetOutputExists22',put(c,output(22,28,20,3))),True)
reject('second Well context changed',lambda c:c['definitions'].__setitem__('RetainedSecondParameterWell3_31',put(c,wf(22,31))),True)
reject('source stage metadata points to Gamma3',lambda c:c['source_positions'].__setitem__('C1_Gamma2',6756),True)
reject('wrong native parent',lambda c:c.__setitem__('parent_certificate_sha256','0'*64),True)
assert time.monotonic()-START<20
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_GAMMA2_STAGE3_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW','generator_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'inputs':inputs,'source_positions':cert['source_positions'],'export':NAME,'free_labels':[1,3,17,20],'source_target_output_rows':[27,22],'output_support_retained':23,'filter':'AllD6 AllD7(App(output,6,7) iff App17 AND (NOT App20 -> App3))','full_source_grammar_constructed_and_matched':True,'complete_union_filter_preserved_under_output_transport':True,'both_parameter_rows_preserved':[20,3],'both_parameter_contexts_retained':True,'target22_absent_from_all_source_body_labels':True,'source_body_labels':sorted(labs(A)),'unsafe_original_parameter22_rejected':True,'stage2_proof_consumed':False,'intermediate_assumed_as_theorem':False,'capture_events':0,'construction_seconds':construction,'saved_native_replay_seconds':replay_seconds,'total_seconds':time.monotonic()-START,'bytes':len(raw),'serialized_terms':len(saved['terms']),'authoring_nodes':len(nodes),'native_templates_replayed':len(done),'all_native_rows':sum(len(s['proof'])for s in done.values()),'root_rows':len(new['proof']),'reachable_root_rows':sum(n==NAME for n,j in seen),'reachable_closure_rows':len(seen),'literal_guards':[[terms[a][1],terms[b][1]]for a,b in required],'actual_parent_calls':sorted({r['args'][0]for r in new['proof']if r['rule']=='CALL'}),'native_rule_counts':dict(counts),'compiler_branches':dict(api['branches']),'negative_controls':negatives,'scope':cert['meaning']}
with(OUT/'stage3-producer-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
watchdog.cancel();print(json.dumps({k:v for k,v in report.items()if k not in['inputs','literal_guards','actual_parent_calls','native_rule_counts','compiler_branches']},indent=2))
