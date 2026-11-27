"""Small static source/constant check for the conventional PRA helper corollary.
Does not check the mathematical proof, replay native rows or expand numerals.
"""
from pathlib import Path
from functools import lru_cache
import argparse,hashlib,json,time
START=time.monotonic();SELF=Path(__file__).resolve();O=SELF.parent;R=SELF.parents[3]
PINS={
'lanes/integration/pra-proof-translation-technique-review/pra-positive-vta-corollary.txt':'d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b',
'lanes/integration/pra-proof-translation-technique-review/fixed-library-instantiation-append-lemma.txt':'493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d',
'lanes/integration/pra-proof-translation-technique-review/vta-simultaneous-induction-contracts.txt':'50404fb7ded0bc492c438115712e7bc071e89db892e94bc9863808879d05f40f',
'lanes/q-machine/viable-alternative/positive-native-compiler-composite-statement.txt':'76fe9a6b349b3d2405e1eb151721a99547bcce9e8e40db932358da3a2d3bd880',
'lanes/q-machine/viable-alternative/bounded-native-driver-history.txt':'086858f74e0e3973f4f54dbf77c38a5a00b87ad3fc7527f8a1369a3a757b7957',
'lanes/logical-basis/bb195-metatheory/uniform-native-emitter-delta0.txt':'1fade21c9da8c20266c277498f27b7225ff6bd60e4b1154c486fb2c1471eff13',
'lanes/logical-basis/bb195-metatheory/uniform-emitter-packet-bound-addendum.txt':'95b4cbaec06b07573186b874b9a2c3f2df7550ca2c114a47b4e3b4bf2a96254e',
'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
'lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json':'3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36',
'lanes/equality-seed/full-q-n-calculus/positive-raw-common-radix-intake.txt':'b5950d02a54a9a32368f96ef4ff4ef2bff3e57fad7d3a99e4ca7eabc4a9d7d93',
'lanes/k-schema/viable-alternative/capture-safe-substitution-bounded-history.txt':'8dd94d2d97caafb872aa568cea1e0d2122e88bc385727b3f0f64f86114ba1c31',
'lanes/logical-basis/bb195-metatheory/q218-source-kind-map-proof.txt':'57b54ec1c954958c1e17b620dfed60fe02a92e56b8f14ac5e54a88479b8b983b',
'lanes/bb196-lean-weak-theory/reference/vendor__Foundation__Foundation__FirstOrder__Arithmetic__Exponential__Exp.lean':'16b0e560464126d33d6a140fa2853c27834e281885e4b5bb97db1f42528a6082',
'lanes/bb196-lean-weak-theory/reference/vendor__Foundation__Foundation__FirstOrder__Arithmetic__Exponential__Log.lean':'0e334f86caddb1eb205909738096e73d9ec80a2c9b57f8c7469086f0da9be5d5',
}
EXTRA=[
'lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt',
'lanes/q-machine/viable-alternative/positive-recursive-driver-all-input-review.txt',
'review/q-positive-compiler-root-review.txt',
'lanes/logical-basis/bb195-metatheory/bounded-scan-existence-from-omega1.txt',
'lanes/equality-seed/full-q-n-calculus/positive-parse-retained-ast-interface.txt',
]
inputs={};blobs={}
for rel in list(PINS)+EXTRA:
 raw=(R/rel).read_bytes();assert len(raw)<3*1024*1024
 sha=hashlib.sha256(raw).hexdigest()
 if rel in PINS:assert sha==PINS[rel],rel
 inputs[rel]={'sha256':sha,'bytes':len(raw)};blobs[rel]=raw
c=json.loads(blobs['lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json'])
ts=c['terms'];assert len(ts)<50000;proved={}
for schema in c['templates']:
 pars=schema['parameters'];ix={t:i for i,t in enumerate(pars)};k=len(pars)
 def mx(*ps):return tuple(max(p[i]for p in ps)for i in range(k+1))
 @lru_cache(None)
 def profile(t):
  z=ts[t]
  if z[0]=='VAR':
   a=[-1]*(k+1);a[ix[t]]=0;return tuple(a)
  if z[0]=='NUM':return tuple([-1]*k+[0])
  assert z[0]in('I','Q','R','E')and all(type(t1)is int and 0<=t1<t for t1 in z[1:])
  q=mx(profile(z[1]),profile(z[2]));return tuple(x+1 if x>=0 else -1 for x in q)
 sizes=[];profiles=[]
 for j,row in enumerate(schema['proof']):
  kind=row['rule'];a=row['args'];q=profile(row['formula'])
  if kind=='CALL':
   child,actual,_=a;assert child in proved
   sz,cp=proved[child];aps=[profile(t)for t in actual];assert len(aps)+1==len(cp)
   v=[-1]*(k+1);v[-1]=cp[-1]
   for arg,d in enumerate(cp[:-1]):
    if d>=0:
     for h,e in enumerate(aps[arg]):
      if e>=0:v[h]=max(v[h],d+e)
   q=mx(q,tuple(v))
  elif kind=='MP':
   assert all(0<=i<j for i in a);sz=1+sizes[a[0]]+sizes[a[1]];q=mx(q,profiles[a[0]],profiles[a[1]])
  elif kind=='GEN':
   assert 0<=a[1]<j;sz=1+sizes[a[1]];q=mx(q,profile(a[0]),profiles[a[1]])
  else:
   assert kind in('R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218')
   sz=1;q=mx(q,*(profile(t)for t in(a[:4]if kind=='R8'else a)))
  sizes.append(sz);profiles.append(q)
 e=schema['endpoint'];assert 0<=e<len(sizes)
 proved[schema['name']]=(sizes[e],profiles[e])
maxrows=max(z[0]for z in proved.values());maxdepth=max(max(z[1])for z in proved.values());literal=max(z[1]for z in ts if z[0]=='NUM')
assert (len(proved),maxrows,maxdepth,literal)==(95,6303316,52,1)
assert maxrows<2**23 and 168*2**23<2**31
report={
 'status':'STATIC_PRA_COROLLARY_SOURCE_AND_FIXED_CONSTANTS_CHECKED',
 'script_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'inputs':inputs,
 'constant_method':'Finite earlier-template/row integer recurrences for endpoint-tree counts and composed per-parameter/constant constructor-depth profiles. Formula correctness and numeric guards are not replayed by this script.',
 'constants':{'templates':len(proved),'term_nodes':len(ts),'max_endpoint_tree_rows':maxrows,'maximum_substituted_numeric_depth':maxdepth,'maximum_literal_NUM':literal},
 'finding':'The inspected construction supplies actual bounded helper proof packets. PRA realizes its explicit PR resources and bounded inductions. Raw syntax and FV side conditions remain essential inputs.',
 'corollary_function_choice':'Totalized bounded selection of exact PackedNativeProof218 packets below Env after deterministic exact substitution; not claimed equal to the capped Python generator bytes.',
 'bound_expression':'Env(c,x,y)=2^(2^160*(bitlength(max(2,c,x,y))+1)^8)',
 'source_discrepancy':'The vendored checkout Exp.lean is not the pinned reference byte version; all Exp claims here bind the reference hash16b0e560. An invalid wildcard directory search was corrected by using known explicit sources; no mathematical input was changed.',
 'scope':{'conventional_proof_pending_independent_review':True,'native_replays':0,'expanded_proofs_or_resource_numerals':0,'kernel_builds':0,'full_Q_translation_claim':False,'machine_claim':False},
 'seconds':time.monotonic()-START}
assert report['seconds']<10
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<100000
ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
if args.receipt:
 p=O/args.receipt;assert p.parent.resolve()==O and p.suffix=='.json'
 with p.open('xb')as f:f.write(raw)
print(json.dumps({'script_sha256':report['script_sha256'],'receipt_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'constants':report['constants'],'seconds':report['seconds']},indent=2))
