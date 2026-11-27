"""Bounded definition/binding diagnostics; no native proof claim."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,importlib.util,copy
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
p=H/'expand_supported_definition_block_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='f89cc489e62d94443b1608da5dcb26dc5917a6b9ac008a9cfa018da2434ed51b'
s=importlib.util.spec_from_file_location('support_expander_v1',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(H/'supported-definition-block-v1.json','9b64826ed2c0740d59a9d8cb938f51f5dd06cd98d6762f9009c87f77f273743c')
P=read(M/'native-empty-supported-row-certificate.json','abbc0db5586b933b23d1b152f59800dec8d35baa8a1c7ba9749fcd3c16c0af1b')
B=read(E/'native-empty-bijection-certificate.json','1e6569cbc2f0de5d053c8e38c482e37e9f1c42b85e7f86184ec407bf14c048cc')
Q=read(E/'native-empty-relation-equality-certificate.json','3a96d02917ebb590d17df2fb56e29a675efd4f0b967415db85ffcc7f1ba23142')
S=read(M/'native-empty-supported-subset-certificate.json','a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18')
# Shared de Bruijn interner checks alpha equality without constructing formula trees.
interner={}
def intern(t):
 if len(interner)>100000:raise AssertionError('canonical cap')
 if t not in interner:interner[t]=len(interner)
 return interner[t]
def reader(terms):
 @lru_cache(None)
 def canon(t,scope=()):
  a=terms[t]
  def var(j):
   z=terms[j];assert z[0]=='NUM' and z[1]>0
   return ('bound',scope.index(z[1])) if z[1] in scope else ('free',z[1])
  if a[0]=='NUM':assert a[1]==1;return intern(('F',))
  if a[0]=='R':return intern(('R',var(a[1]),var(a[2])))
  if a[0]=='I':return intern(('I',canon(a[1],scope),canon(a[2],scope)))
  assert a[0]=='Q';z=terms[a[1]];assert z[0]=='NUM' and z[1]>0
  return intern(('Q',canon(a[2],(z[1],)+scope)))
 @lru_cache(None)
 def free(t):
  a=terms[t]
  if a[0]=='NUM':assert a[1]==1;return frozenset()
  if a[0]=='R':return frozenset(terms[j][1] for j in a[1:])
  if a[0]=='I':return free(a[1])|free(a[2])
  assert a[0]=='Q';return free(a[2])-{terms[a[1]][1]}
 return canon,free
canon,fv=reader(C['terms'])
expected={'D_row':{1,3},'App_row_uv':{1,3,6,7},'Well_row_support':{1,3,4},'NoApp_row':{1,3},'EmptyObject_row':{1,3},'Class_X':{1,11},'EmptyClass_X':{1,11},'EqRel_AX':{1,3,11},'Subset_AX':{1,3,11},'RelGuard_A':{1,3,4},'Fun_AXY':{1,3,11,15},'Bij_AXY':{1,3,11,15}}
assert set(expected)==set(C['roots'])
for name,r in C['roots'].items():assert fv(r)==expected[name];canon(r)
comparisons=[]
for name,key in [('App_row_uv','App_ruv'),('Well_row_support','Well_rc'),('NoApp_row','NoApp'),('EmptyObject_row','Empty_r')]:
 c0,_=reader(P['terms']);assert canon(C['roots'][name])==c0(P['definitions'][key]);comparisons.append(name)
c0,_=reader(Q['terms']);assert canon(C['roots']['EqRel_AX'])==c0(Q['definitions']['EqRel_rs']);comparisons.append('EqRel_AX')
# The earlier subset has the opposite displayed relation order; construct exact order.
e=m.Expander([1,3,4,11,12]);root=e.Subset((11,12),(3,4));cc,_=reader(e.terms);c0,_=reader(S['terms']);assert cc(root)==c0(S['definitions']['OtherSubsetOriginal']);comparisons.append('Subset_XA')
# Match the earlier Bij's X-row11 and Y-row12 with separate support coordinates.
e=m.Expander([1,3,4,11,12,14,15]);fx=e.Fun((3,4),(11,14),(12,15));bx=e.Bij((3,4),(11,14),(12,15));cc,_=reader(e.terms);c0,_=reader(B['terms'])
assert cc(fx)==c0(B['definitions']['Fun_fXY']);assert cc(bx)==c0(B['definitions']['Bij_fXY']);comparisons+=['Fun_fixed','Bij_fixed']
# Larger ambient support and a different reserved probe change names only.
e=m.Expander([1,3,4,6,7,11,12,15,16,77],probe=8192)
r=e.Bij((3,4),(11,12),(15,16));cc,_=reader(e.terms);assert cc(r)==canon(C['roots']['Bij_AXY']);comparisons.append('ambient_freshness_alpha')
# A memoized hit and duplicated point parameters are deterministic and capture-safe.
assert r==e.Bij((3,4),(11,12),(15,16));dd=e.App((3,4),6,6);cc,ff=reader(e.terms);assert ff(dd)=={1,3,6};cc(dd)
# Role validation and hard caps are separate from successful-input correctness.
negative=[]
for name,fn in [('zero_free',lambda:m.Expander([0,1])),('probe_free',lambda:m.Expander([1,4096])),('missing_coordinate',lambda:e.App((3,),6,7)),('unknown_label',lambda:e.App((3,4),999,7)),('probe_argument',lambda:e.Nb(8192,1)),('depth_cap',lambda:m.Expander([1,3,4],depth_cap=1).Well((3,4))),('node_cap',lambda:m.Expander([1,3,4],node_cap=5).Well((3,4)))]:
 try:fn()
 except (ValueError,m.Limit):negative.append(name)
 else:raise AssertionError(name)
# Corrupt a used fixed root relation slot: canonical identity must fail.
t=copy.deepcopy(C['terms']);app=C['roots']['App_row_uv'];rslot=next(j for j,x in enumerate(t) if x[0]=='R' and t[x[1]]==['NUM',3]);old=t[rslot][1];t[rslot][1]=next(j for j,x in enumerate(t) if x==['NUM',4]);bad,_=reader(t)
assert bad(app)!=canon(app);negative.append('wrong_row_rejected_by_alpha')
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SUPPORTED_DEFINITION_BLOCK_BOUNDED_CHECK_PASS','expander_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'definitions_sha256':'9b64826ed2c0740d59a9d8cb938f51f5dd06cd98d6762f9009c87f77f273743c','nodes':len(C['terms']),'canonical_nodes':len(interner),'alpha_comparisons':comparisons,'negative_controls':negative,'root_free_labels':{k:sorted(v) for k,v in expected.items()},'scope':'Definition expansion and bounded binding checks only. No final P/U/D/J/EqD expansion or E0 native proof.'}
out=H/'supported-definition-block-v1-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
