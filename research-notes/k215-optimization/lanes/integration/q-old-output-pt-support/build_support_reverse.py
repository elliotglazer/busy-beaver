"""Exact native reverse support-alpha at output PT. No whole PT claim."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,threading,os
SELF=Path(__file__).resolve(); OUT=SELF.parent; ROOT=OUT.parents[2]
START=time.monotonic()
watchdog=threading.Timer(19,lambda:os._exit(124));watchdog.daemon=True;watchdog.start()
E=ROOT/'lanes/equality-seed/full-q-n-calculus'; K=ROOT/'lanes/k-schema/viable-alternative'; M=ROOT/'lanes/logical-basis/bb195-metatheory'
inputs={}
def read(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 inputs[str(p.relative_to(ROOT)).replace('\\','/')]={'sha256':pin,'bytes':len(raw)}
 return raw
SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'
WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
sp=json.loads(read(E/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP))
w=json.loads(read(K/'native-c1-whole-witness-coordinate-certificate.json',WP))
# Parse source formulas from the entire actual witness/spine, not source-label metadata.
def raw_ops(c):
 tt=c['terms'];F=tt.index(['NUM',1])
 def imp(j):assert tt[j][0]=='I';return tt[j][1:]
 def both(j):
  a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
 def ad(j,v):assert tt[j][0]=='Q' and tt[tt[j][1]]==['NUM',v];return imp(tt[j][2])
 def ed(j,v):
  q,f=imp(j);assert f==F and tt[q][0]=='Q' and tt[tt[q][1]]==['NUM',v]
  b,f=imp(tt[q][2]);assert f==F;return both(b)
 return imp,both,ad,ed
si,sb,sa,se=raw_ops(sp);wi,wb,wa,we=raw_ops(w)
_,h27=si(sp['output']);old2,_=si(h27);assert old2==4047
r=next(x for x in w['templates'] if x['name']==w['roots'][0]);_,j=wi(r['output']);_,j=we(j,27);typed,_=we(j,28)
_,j=wb(typed);_,j=wb(j);_,j=wb(j);old1,_=wb(j);assert old1==18676
def output_pt(old,imp,both,ad,ed):
 _,j=ad(old,40);_,j=ad(j,41);_,j=imp(j);_,j=imp(j);_,j=ed(j,42);_,j=ed(j,43);_,j=both(j);pt,_=both(j);return pt
pt1=output_pt(old1,wi,wb,wa,we);pt2=output_pt(old2,si,sb,sa,se)
assert (pt1,pt2)==(7457,1111)
_,q1=wa(pt1,17);_,q2=sa(pt2,17)
assert w['terms'][w['terms'][q1][1]]==['NUM',21] and sp['terms'][sp['terms'][q2][1]]==['NUM',20]
b1=w['terms'][q1][2];b2=sp['terms'][q2][2]

def parse_exact(c,j):
 @lru_cache(None)
 def go(k):
  z=c['terms'][k]
  if z[0]=='NUM':assert z==['NUM',1];return ('F',)
  if z[0]=='R':return ('R',*(c['terms'][x][1] for x in z[1:]))
  if z[0]=='Q':return ('Q',c['terms'][z[1]][1],go(z[2]))
  assert z[0]=='I';return ('I',go(z[1]),go(z[2]))
 return go(j)
# The existing compiler supplies only actual native derivations. Its main body is excluded.
seed=E/'build_native_c2_gamma1_outer_alpha.py'
src=read(seed,'b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78').decode('utf-8-sig')
for p,h in [(M/'native-atom-alpha.py','903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'),(K/'build_native_recursive_example.py','03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'),(M/'build-native-empty-row-supported-well.py','560d6d90a97246fdb61ccc9e9ae36b279e13b78000fd3aac80a73c9f1b6e7925'),(K/'build_native_actual_c2_constant_edge.py','ad1034463d7b92b37c50ee87891ea31c155fcc04196c5c1e8ace48b57ad63495')]:read(p,h)
assert src.count('source=load(')==1
api={'__file__':str(seed)};exec(compile(src.split('source=load(')[0],str(seed),'exec'),api)
assert api['PIN']==BP
terms=api['terms'];nodes=api['nodes'];prefix=api['prefix'];base=api['base'];num=api['num'];enc=api['enc'];subst=api['subst'];fv=api['fv'];labs=api['labs'];I=api['I'];Q=api['Q'];Eterm=api['E']
oldmark=api['mark']
def mark(s):
 assert time.monotonic()-START<12 and len(terms)<48000 and len(nodes)<45000
 oldmark(s)
api['mark']=mark
B=parse_exact(sp,b2);A=subst(B,20,21);P0=parse_exact(sp,1065)
assert subst(A,21,20)==B
assert fv(A)=={1,17,21,42} and fv(B)=={1,17,20,42}
assert 20 not in labs(A) and 21 not in fv(B)
def split_body(b):
 guards=[]
 for _ in range(3):assert b[0]=='I';guards.append(b[1]);b=b[2]
 return guards,b
ag,ap=split_body(A);bg,bp=split_body(B);cg,cp=split_body(parse_exact(w,b1))
assert ag==cg and ap==bp==P0 and cp==parse_exact(w,7385) and cp!=P0
assert 20 not in labs(P0) and 21 in labs(P0) and subst(P0,21,20)==P0
SA=('Q',21,A);TB=('Q',20,B);GOAL=('I',SA,TB)
assert fv(SA)==fv(TB)=={1,17,42}
# One paid Alpha proof; transport, both vacuities, and all internal same-binder cases are emitted.
before=time.monotonic();out,unused_reverse=api['Alpha'](A,21,20)
assert nodes[out][2]==I(enc(SA),enc(TB)) and not nodes[out][3]
NAME='oldOutputPTSupport21To20'
required=sorted(api['required'](out));assert all(terms[x][0]==terms[y][0]=='NUM' and terms[x][1]!=terms[y][1] for x,y in required)
new=api['export'](NAME,(),out,[list(x)for x in required]);assert len(new['proof'])<22000
cert={**base,'format':'native-old-output-pt-support21-to20-v1','templates':prefix['templates']+[new],'roots':[NAME],'parent_certificate_sha256':BP,'parent_files':{'native97':'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'},'source_pins':{'C1_witness':WP,'specialization':SP},'source_positions':{'C1_U':old1,'specialized_U':old2,'C1_PT':pt1,'specialized_PT':pt2,'C1_support_Q21':q1,'specialized_support_Q20':q2,'specialized_body':b2,'C1_P0':7385,'specialized_P0':1065},'definitions':{'ReverseSupportSourceQ21':enc(SA),'ReverseSupportTargetQ20':enc(TB),'SourceBody':enc(A),'TargetBody':enc(B),'PreservedP0':enc(P0),'C1OutputPT7457':enc(parse_exact(w,pt1)),'SpecializedOutputPT1111':enc(parse_exact(sp,pt2))},'meaning':'Exact Q21(S(B,20,21))->Q20(B) in outputPT1111. Same complete specialized P0 retained. Paid native transport/vacuity/quantifier proof. No whole PT, reverse P0, old U, or C1 claim.'}
cert['terms']=copy.deepcopy(terms);assert len(cert['terms'])<50000
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
construction=time.monotonic()-before
# Strict native semantics with exact original checker and Q218 source pins.
reader=M/'check-native-library-q218.py';rc=read(reader,'b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750').decode('utf-8-sig')
read(E/'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e')
read(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36')
read(K/'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')
body=[]
for st in ast.parse(rc).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
expected_defs={k:parse_exact(cert,j) for k,j in cert['definitions'].items()}
def source_check(c):
 assert c['format']==cert['format'] and c['source_pins']==cert['source_pins'] and c['source_positions']==cert['source_positions']
 assert c['parent_certificate_sha256']==BP and c['templates'][:97]==prefix['templates'] and c['terms'][:len(prefix['terms'])]==prefix['terms']
 assert len(c['templates'])==98 and c['roots']==[NAME]
 assert {k:parse_exact(c,j) for k,j in c['definitions'].items()}==expected_defs
 r=c['templates'][-1];assert r['name']==NAME and not r['parameters'] and not r['guards']
 assert parse_exact(c,r['output'])==GOAL
 assert all(c['terms'][x][0]==c['terms'][y][0]=='NUM' and c['terms'][x][1]!=c['terms'][y][1] for x,y in r['disequalities'])
 return True
source_check(cert)
# Save then replay the actual serialized object, including all97 inherited native templates.
file=OUT/'native-old-output-pt-support-certificate.json'
with file.open('xb')as f:f.write(raw)
saved=json.loads(file.read_bytes());before=time.monotonic();done,sz,dep,counts=replay(saved);replay_seconds=time.monotonic()-before
assert NAME in done and not counts.get('CODE_ALIAS_R00',0)
# Every new row is consumed by the selected endpoint.
seen=set()
def visit(j):
 if j in seen:return
 seen.add(j);r=new['proof'][j]
 if r['rule']=='MP':visit(r['args'][0]);visit(r['args'][1])
 elif r['rule']=='GEN':visit(r['args'][1])
visit(new['endpoint']);assert len(seen)==len(new['proof'])
negative=[]
def reject(label,edit,source_only=False):
 assert time.monotonic()-START<18
 bad=copy.deepcopy(saved);edit(bad)
 try:source_check(bad) if source_only else replay(bad)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError('corruption accepted: '+label)
def put(c,a):
 n=enc(a);c['terms']=copy.deepcopy(terms);return n
reject('missing required guard',lambda c:c['templates'][-1]['disequalities'].pop(len(required)//2))
reject('unpaid ALPHA rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','ALPHA'))
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
def badmp(c):
 rows=c['templates'][-1]['proof'];j=next(i for i,r in enumerate(rows) if r['rule']=='MP');rows[j]['args'][0]=j
reject('self MP',badmp)
reject('opposite direction',lambda c:c['templates'][-1].__setitem__('output',put(c,('I',TB,SA))))
reject('unconditional target',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['ReverseSupportTargetQ20']))
reject('changed ambient42 to40',lambda c:c['definitions'].__setitem__('ReverseSupportSourceQ21',put(c,subst(SA,42,40))),True)
reject('target binder captures wrong variable',lambda c:c['definitions'].__setitem__('ReverseSupportTargetQ20',put(c,('Q',21,B))),True)
reject('P0 replaced by C1 matrix',lambda c:c['definitions'].__setitem__('PreservedP0',put(c,cp)),True)
reject('source body drops domain guard',lambda c:c['definitions'].__setitem__('SourceBody',put(c,A[2])),True)
reject('wrong native parent',lambda c:c.__setitem__('parent_certificate_sha256','0'*64),True)
assert time.monotonic()-START<19
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_PRODUCER_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'inputs':inputs,'source_positions':cert['source_positions'],'export':NAME,'free_labels':[1,17,42],'capture_events':[],'bound21_in_P0_retained':True,'bytes':len(raw),'serialized_terms':len(saved['terms']),'authoring_nodes':len(nodes),'native_templates_replayed':len(done),'root_rows':len(new['proof']),'reachable_root_rows':len(seen),'literal_guards':[ [saved['terms'][x][1],saved['terms'][y][1]] for x,y in required],'actual_parent_calls':sorted({r['args'][0] for r in new['proof']if r['rule']=='CALL'}),'native_rule_counts':dict(counts),'branches':dict(api['branches']),'construction_seconds':construction,'saved_native_replay_seconds':replay_seconds,'negative_controls':negative,'total_seconds':time.monotonic()-START,'scope':cert['meaning']}
with(OUT/'producer-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
watchdog.cancel()
print(json.dumps({k:v for k,v in report.items()if k not in ['inputs','literal_guards','native_rule_counts','branches','actual_parent_calls']},indent=2))
