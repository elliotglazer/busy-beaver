"""Static source identity/dimension checks, not a native proof replay.
Run without arguments for a compact result; --receipt NAME.json writes a new
receipt only inside this script's owned lane, using exclusive creation.
"""
from pathlib import Path
import argparse, hashlib, json, time
START=time.monotonic()
SELF=Path(__file__).resolve(); OUT=SELF.parent; ROOT=SELF.parents[3]
PINS={
 'lanes/integration/pra-proof-translation-technique-review/source-review.json':'04e0bd33cdf2d755c5322b0bdc82851866cf188de87b5af7b1e0bd7215729b77',
 'lanes/integration/pra-proof-translation-technique-review/inventory_translation.py':'d0fa091b72ddc6621ad3c473f064cccfbe7766a5b2938cfa783de0c0f089a9c1',
 'lanes/integration/pra-proof-translation-technique-review/fixed-library-instantiation-append-lemma.txt':'493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d',
 'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c',
 'lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json':'3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36',
 'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py':'e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e',
 'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py':'b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750',
 'lanes/k-schema/viable-alternative/q218-logical-delta-audit.json':'a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29',
 'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
}
EXTRA=[
 'lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof.py',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof-bounded.py',
 'lanes/k-schema/viable-alternative/r-only-positive-frontend-normalization.txt',
]
inputs={}; blobs={}
for rel in list(PINS)+EXTRA:
 p=ROOT/rel; raw=p.read_bytes(); assert len(raw)<3*1024*1024
 sha=hashlib.sha256(raw).hexdigest()
 if rel in PINS: assert sha==PINS[rel],rel
 inputs[rel]={'sha256':sha,'bytes':len(raw)}; blobs[rel]=raw
load=lambda rel:json.loads(blobs[rel])
L=load('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json')
B=load('lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json')
assert L['terms'][:len(B['terms'])]==B['terms']
assert L['templates'][:len(B['templates'])]==B['templates']
assert L['source_pin']==B['source_pin']==PINS['lanes/q-machine/viable-alternative/q-full218/source.sites.json']
terms=L['terms']; schemas=L['templates']
assert len(terms)==7694 and len(schemas)==97 and len(terms)<50000
assert max(t[1] for t in terms if t[0]=='NUM')==4096
for i,t in enumerate(terms):
 if t[0] in ('I','Q','R','E'):
  assert len(t)==3 and all(type(c)is int and 0<=c<i for c in t[1:])
 else: assert t[0] in ('VAR','NUM')
assert max(len(s['parameters']) for s in schemas)==6
assert max(len(s['proof']) for s in schemas)==499
names={}; lengths=[]; counts={}
for k,s in enumerate(schemas):
 assert s['name'] not in names
 end=s['endpoint']; assert type(end)is int and 0<=end<len(s['proof'])
 length=0
 for j,row in enumerate(s['proof']):
  rule=row['rule']; counts[rule]=counts.get(rule,0)+1
  assert rule in ('CALL','MP','GEN','R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218')
  if rule=='CALL':
   child=row['args'][0]; assert child in names
   c=lengths[names[child]]
  else: c=1
  if j<=end:length+=c
 assert 1<=length<=499**(k+1)
 names[s['name']]=k; lengths.append(length)
# An independent small symbolic construction binds the new gate order. This is
# an AST equality check, not proof replay or literal-machine interpretation.
I=lambda a,b:['I',a,b]
Q=lambda x,a:['Q',x,a]
R=lambda a,b:['R',a,b]
E=lambda a,b:['E',a,b]
N=lambda a:I(a,'F')
EX=lambda x,a:N(Q(x,N(a)))
AND=lambda a,b:N(I(a,N(b)))
a,b,c='a','b','c'; z=E(a,b); t=R(a,b); x=R(z,t); y=R(a,t); zz=E(t,b)
theory=EX(z,Q(t,AND(I(I(y,zz),x),I(x,I(y,zz)))))
ev=I(E(a,b),Q(c,E(a,b))); mv=I(R(a,b),Q(c,R(a,b)))
g218=N(I(theory,I(ev,I(mv,'F')))); g219=N(I(ev,I(mv,N(theory))))
audit=load('lanes/k-schema/viable-alternative/q218-logical-delta-audit.json')
assert audit['sources']['218']['forms'][1]==g218
assert audit['sources']['219']['forms'][1]==g219
assert g218!=g219
assert audit['sources']['218']['source_sha256']==L['source_pin']
# Small exact arithmetic observations explain guard hypotheses; these are
# counterexamples to dropping guards, not evidence for universal correctness.
i=lambda a,b:2*(a+b)*(a+b+1)+4*b
assert i(0,0)+1==1
assert 0<=0 and not 1<=0
assert 2!=0 and not 0!=0
report={
 'status':'STATIC_SOURCE_PINS_AND_BOUND_DIMENSIONS_CHECKED',
 'checker_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),
 'inputs':inputs,
 'dimensions':{'templates':len(schemas),'terms':len(terms),'maximum_rows':499,'maximum_arity':6,'maximum_NUM':4096,'rule_counts':counts,'maximum_selected_prefix_emitted_length':max(lengths),'symbolic_uniform_length_bound':'499^97','value_bound':'B_(98*7694)(max(4096,actuals)), B_0(M)=M, B_(k+1)(M)=8*(B_k(M)+1)^2'},
 'checks':['exact native95 prefix of native97','earlier-template CALL order','backward constructor DAG references','selected-prefix length recurrence and bound','Q218 exact theory/Ev/Mv AST against pinned audit','Q219 gate is a different AST'],
 'guard_observations':['R8 uses <= and permits equality','a false numeric R8 comparison is excluded','different symbolic NUM1 and R00 can evaluate equally','identifying gate c with a violates a required guard'],
 'proof_status':'The accompanying conventional source proof is pending independent mathematical review. This script does not check that proof or establish the full Check218(L) premise.',
 'scope':{'full_native_replays':0,'expanded_native_rows_emitted':0,'kernel_builds':0,'PRA_internalization':False,'literal_machine_claim':False},
 'failed_read':'A preliminary lookup placed positive-native-compiler-q218-transfer.txt in the logical-basis lane; the correct q-machine path was located and read. No source or proof was changed.',
 'seconds':time.monotonic()-START,
}
assert report['seconds']<10
ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
raw=(json.dumps(report,indent=2)+'\n').encode(); assert len(raw)<100000
if args.receipt:
 p=OUT/args.receipt
 assert p.parent.resolve()==OUT and p.suffix=='.json'
 with p.open('xb')as f:f.write(raw)
print(json.dumps({'receipt_sha256':hashlib.sha256(raw).hexdigest(),'checker_sha256':report['checker_sha256'],'seconds':report['seconds'],'maximum_selected_prefix_emitted_length':max(lengths),'status':report['status'],'receipt':args.receipt},indent=2))
