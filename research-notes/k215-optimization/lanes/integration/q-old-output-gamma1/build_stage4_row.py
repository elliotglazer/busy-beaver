"""Standalone Gamma1 stage4: outer parameter row20 to12, exact specialized329 target."""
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
_,tail=wb(p01);g1,_=wb(tail);_,tail=sb(p02);g2,_=sb(tail);assert(g1,g2)==(6649,329)
_,j=wa(g1,20);_,j=wa(j,12);pw,out=wi(j);d27,stage1=we(out,27);d28,matrix=we(stage1,28);well,filterid=wb(matrix)
assert out==6644 and stage1==6638
# Independently construct the full old grammar, including negative parameter filter.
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
def filt(r,a):return ad(6,ad(7,equiv(app(r,6,7),aa(app(17,6,7),nn(app(a,6,7))))))
FILT=filt(27,20);SRC=ed(28,aa(wf(27,28),FILT));TGT=ed(23,aa(wf(27,23),FILT));GOAL=ii(SRC,TGT)
G1=ad(20,ad(12,ii(wf(20,12),ed(27,SRC))));G2=ad(12,ad(21,ii(wf(12,21),ed(22,ed(23,aa(wf(22,23),filt(22,12)))))))
assert parse(w,g1)==G1 and parse(sp,g2)==G2 and parse(w,stage1)==SRC
assert parse(w,pw)==wf(20,12)and parse(w,d27)==dd(27)and parse(w,d28)==dd(28)and parse(w,well)==wf(27,28)and parse(w,filterid)==FILT
assert parse(req,req['roots']['Gamma1Source'])==G1 and parse(req,req['roots']['Gamma1Target'])==G2
assert parse(req,req['roots']['Gamma0FilterFixed27_20'])!=FILT
# A syntactic intermediate, not an assumed theorem and not a stage1 proof import.
STAGE1SRC,STAGE1TGT=SRC,TGT
SRC=ed(27,STAGE1TGT)
TGT=ed(22,ed(23,aa(wf(22,23),filt(22,20))))
GOAL=ii(SRC,TGT)
STAGE2SRC,STAGE2TGT=SRC,TGT
O2=STAGE2TGT
SRC=qq(12,ii(dd(12),ii(wf(20,12),O2)))
TGT=qq(21,ii(dd(21),ii(wf(20,21),O2)))
GOAL=ii(SRC,TGT)
s2=json.loads(read(OUT/'native-old-output-gamma1-output-row-certificate.json','0c12391ac04771a876151219c81043bca8d97a3b11ac1bc5c033d657350563db'))
assert parse(s2,s2['definitions']['TargetOutputExists22'])==O2
plan=json.loads(read(OUT/'next-step-formulas.json','0d4498df43b7be1e0031a3d0ce1fad1053969f46137c26648e9007ca38fa1ec1'))
assert parse(plan,plan['roots']['ParameterSupportStage3Required'])==GOAL
STAGE3SRC,STAGE3TGT=SRC,TGT
SRC=ad(20,STAGE3TGT)
TGT=G2
GOAL=ii(SRC,TGT)
s3=json.loads(read(OUT/'native-old-output-gamma1-parameter-support-certificate.json','34c8ce9e0c63652d4e0664fedfef002803d6b22b0ac6f6efa79b5a48aae804b1'))
assert parse(s3,s3['definitions']['TargetParameterSupport21'])==STAGE3TGT
assert parse(plan,plan['roots']['ParameterRowStage4Required'])==GOAL
# Load only pinned compiler definitions/prefix, excluding all old production work.
seed=E/'build_native_c2_gamma1_outer_alpha.py';src=read(seed,'b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78').decode('utf-8-sig')
for p,pin in[(M/'native-atom-alpha.py','903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'),(K/'build_native_recursive_example.py','03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'),(M/'build-native-empty-row-supported-well.py','560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'),(K/'build_native_actual_c2_constant_edge.py','ad1034463d7b92b37c50ee87891ea31c155fcc04196c5c1e8ace48b57ad63495')]:read(p,pin)
api={'__file__':str(seed)};assert src.count('source=load(')==1;exec(compile(src.split('source=load(')[0],str(seed),'exec'),api)
assert api['PIN']==BP
terms=api['terms'];nodes=api['nodes'];prefix=api['prefix'];base=api['base'];enc=api['enc'];subst=api['subst'];fv=api['fv'];labs=api['labs'];I=api['I']
oldmark=api['mark']
def mark(label):assert time.monotonic()-START<12 and len(terms)<48000 and len(nodes)<45000;oldmark(label)
api['mark']=mark
A=SRC[2];B=TGT[2];assert SRC==qq(20,A)and TGT==qq(12,B)
assert 12 not in labs(A)and subst(A,20,12)==B and subst(B,12,20)==A
assert fv(SRC)==fv(TGT)=={1,17}
assert subst(app(17,6,7),20,12)==app(17,6,7)and subst(filt(22,20),20,12)==filt(22,12)
assert subst(dd(21),20,12)==dd(21)and subst(dd(22),20,12)==dd(22)and subst(dd(23),20,12)==dd(23)
started=time.monotonic();forward,reverse=api['Alpha'](A,20,12)
proof=forward;assert nodes[proof][2]==I(enc(SRC),enc(TGT))and not nodes[proof][3]
NAME='oldOutputGamma1ParameterRow20To12';required=sorted(api['required'](proof))
assert all(terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]for a,b in required)
new=api['export'](NAME,(),proof,[list(x)for x in required]);assert len(new['proof'])<22000
DEFS={'OriginalGamma1_6649':G1,'UltimateGamma1_329':G2,'SourceParameterRow20':SRC,'TargetParameterRow12':TGT,'SourceBody':A,'TargetBody':B,'SourceOutputO2':O2,'TargetOutputO2':subst(O2,20,12),'SourceFullNegativeFilter':filt(22,20),'TargetFullNegativeFilter':filt(22,12),'SourceWell20_21':wf(20,21),'TargetWell12_21':wf(12,21),'SourceDomain20':dd(20),'TargetDomain12':dd(12),'PreservedParameterSupportDomain21':dd(21)}
cert={**base,'format':'native-old-output-gamma1-parameter-row20-to12-v1','templates':prefix['templates']+[new],'roots':[NAME],'parent_certificate_sha256':BP,'parent_files':{'native97':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'},'source_pins':{'C1_witness':WP,'specialization':SP,'independent_required_formulas':'31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168','stage2_syntax':'0c12391ac04771a876151219c81043bca8d97a3b11ac1bc5c033d657350563db','next_step_formulas':'0d4498df43b7be1e0031a3d0ce1fad1053969f46137c26648e9007ca38fa1ec1','stage3_syntax':'34c8ce9e0c63652d4e0664fedfef002803d6b22b0ac6f6efa79b5a48aae804b1'},'source_positions':{'C1_U':old1,'specialized_U':old2,'C1_PT':pt1,'specialized_PT':pt2,'C1_P0':p01,'specialized_P0':p02,'C1_Gamma1':g1,'specialized_Gamma1':g2,'C1_output_exists27':out,'source_inner_exists28':stage1,'source_inner_domain28':d28,'source_output_well':well,'source_full_negative_filter':filterid},'definitions':{k:enc(v)for k,v in DEFS.items()},'meaning':'Standalone paid Gamma1 outer parameter-row Q20(A4)->Q12(S(A4,20,12)). Source is AllD20 of the exact stage3 target; target is literal specialized Gamma1_329. Parameter support21, output22/support23 and negative filter semantics retained. No intermediate theorem assumed, enclosing composition, full original Gamma1/P0/PT/U or kernel claim.'}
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
file=OUT/'native-old-output-gamma1-parameter-row-certificate.json'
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
reject('wrong parameter-row implication direction',lambda c:c['templates'][-1].__setitem__('output',put(c,ii(TGT,SRC))))
reject('unconditional target',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['TargetParameterRow12']))
positive=ad(6,ad(7,equiv(app(22,6,7),aa(app(17,6,7),app(20,6,7)))))
reject('positive Gamma0 replaces negative Gamma1',lambda c:c['definitions'].__setitem__('SourceFullNegativeFilter',put(c,positive)),True)
lost=ad(6,ad(7,equiv(app(22,6,7),nn(app(20,6,7)))))
reject('outside App17 factor omitted',lambda c:c['definitions'].__setitem__('SourceFullNegativeFilter',put(c,lost)),True)
reject('source parameter changed prematurely20 to12',lambda c:c['definitions'].__setitem__('SourceFullNegativeFilter',put(c,filt(22,12))),True)
reject('target outer D12 dropped',lambda c:c['definitions'].__setitem__('TargetParameterRow12',put(c,qq(12,subst(STAGE3TGT,20,12)))),True)
reject('Well target retains source row20',lambda c:c['definitions'].__setitem__('TargetWell12_21',c['definitions']['SourceWell20_21']),True)
reject('source stage metadata points to Gamma0',lambda c:c['source_positions'].__setitem__('C1_Gamma1',6617),True)
reject('wrong native parent',lambda c:c.__setitem__('parent_certificate_sha256','0'*64),True)
assert time.monotonic()-START<20
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_GAMMA1_STAGE4_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW','generator_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'inputs':inputs,'source_positions':cert['source_positions'],'export':NAME,'free_labels':[1,17],'source_target_parameter_rows':[20,12],'parameter_support21_retained':True,'output_witnesses_retained':[22,23],'target_is_literal_specialized329':True,'filter':'AllD6 AllD7(App(output,6,7) iff App17 AND NOT App20)','full_source_grammar_constructed_and_matched':True,'outside_App17_literally_preserved':True,'negative_App20_becomes_exact_negative_App12':True,'stage1_proof_consumed':False,'intermediate_assumed_as_theorem':False,'capture_events':0,'construction_seconds':construction,'saved_native_replay_seconds':replay_seconds,'total_seconds':time.monotonic()-START,'bytes':len(raw),'serialized_terms':len(saved['terms']),'authoring_nodes':len(nodes),'native_templates_replayed':len(done),'all_native_rows':sum(len(s['proof'])for s in done.values()),'root_rows':len(new['proof']),'reachable_root_rows':sum(n==NAME for n,j in seen),'reachable_closure_rows':len(seen),'literal_guards':[[terms[a][1],terms[b][1]]for a,b in required],'actual_parent_calls':sorted({r['args'][0]for r in new['proof']if r['rule']=='CALL'}),'native_rule_counts':dict(counts),'compiler_branches':dict(api['branches']),'negative_controls':negatives,'scope':cert['meaning']}
with(OUT/'stage4-producer-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
watchdog.cancel();print(json.dumps({k:v for k,v in report.items()if k not in['inputs','literal_guards','actual_parent_calls','native_rule_counts','compiler_branches']},indent=2))
