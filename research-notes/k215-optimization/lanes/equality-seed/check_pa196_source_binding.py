"""Independent symbolic binding of the pinned PA196-based safe-K source."""
from pathlib import Path
import json,hashlib
import check_source_binding as b
from check_pa196_calibration import pcore
H=Path(__file__).resolve().parent
P=H.parent/'formula-encoding/pa196-backend'
base=P/'sites196.json';cand=P/'pa-k-safe-negative.json'
bsha='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
csha='5e9c1ec4777bf80caff1ba000e9b68529f58c78fcfd7bdbdafcd066c50a74f7d'
br,bg=b.read(base,bsha);cr,cg=b.read(cand,csha)
# PA's schema a is register5 (H), b is register4 (D), c is register3.
b.MAC['a'],b.MAC['b']=b.MAC['b'],b.MAC['a']
I,R,Q,E,N,Ex=b.I,b.R,b.Q,b.E,b.N,b.Ex

def parse(ts,partial=False):
 st=[(I(I('a','u'),'b'),291,291)] if partial else []
 for k,lo,hi in ts:
  if k in ['a','b','c','F','Z']:st.append((k,lo,hi));continue
  r,_,_=st.pop();l,start,_=st.pop()
  st.append(((k,r,l) if k=='Q' else (k,l,r),start,hi))
 return st
bt=b.tokens(br,50,131)+b.tokens(br,291,3658)
ct=b.tokens(cr,50,131)+b.tokens(cr,291,4209)
sigs={}
for k,lo,hi in bt:
 sig=b.signature(bg,lo,hi)
 assert all(all(isinstance(t,int) for t in targets) for targets in sig)
 if k in sigs:assert sigs[k]==sig
 else:sigs[k]=sig
for k,lo,hi in ct:assert b.signature(cg,lo,hi)==sigs[k],(k,lo)
assert [x[0] for x in parse(b.tokens(cr,50,131))]==[Q('b','a')]
f=parse(b.tokens(cr,291,4209),True)
a,bb,c,u='a','b','c','u'

def native(t):
 if t==1:return 'F'
 if not isinstance(t,tuple):return t
 k,x,y=t
 return ({'wel':'R','wal':'Q','weq':'E','I':'I'}[k],native(x),native(y))
want=[I(I(I(a,u),bb),I(I(bb,a),I(c,a))),
 I(Ex(bb,Q(bb,a)),a),I(Q(bb,Q(c,a)),Q(c,Q(bb,a))),
 I(R(a,bb),I(E(a,c),R(c,bb))),I(E(a,bb),I(R(c,a),R(c,bb))),
 Ex(bb,E(bb,a)),I(Q(bb,c),I(Q(bb,I(c,a)),Q(bb,a))),
 N(I(I(E(a,bb),Q(c,E(a,bb))),I(I(R(a,bb),Q(c,R(a,bb))),native(pcore(a,bb,c)))))]
assert [x[0] for x in f]==want
edits=[(1677,1703,26),(1703,1729,26),(2746,3557,1362)]
def mapped(i):return i+sum(n-hi+lo for lo,hi,n in edits if hi<=i)
def target(i):
 for lo,hi,n in edits:
  if lo<=i<hi:
   assert i==lo
   return mapped(lo)
 return mapped(i)
count=0
for i,row in enumerate(br):
 if any(lo<=i<hi for lo,hi,_ in edits):continue
 assert row[1:]==cr[mapped(i)][1:]
 assert list(map(target,bg[i]))==cg[mapped(i)]
 count+=1
out={'status':'pass','candidate_sha256':csha,'baseline_sha256':bsha,'candidate_leaves':len(cr),
 'macro_instances':len(ct),'unchanged_instructions_and_edges':count,
 'physical_parameters':{'a':'H=h+y, register5','b':'D=d+x, register4','c':'A=c, register3','u':'incoming d'},
 'chronological_heads':[{'name':n,'interval':[lo,hi],'formula':b.pretty(x)} for n,(x,lo,hi) in zip(['rho8(b,c,a,u)','head1(b,a)','head2(b,c,a)','head3(a,b,c)','head4(a,b,c)','new_head5(b,a)','head6(b,c,a)','safe_K_bundle(a,b,c)'],f)],
 'scope':'Independent source-tree/CFG and macro-AST check. Arithmetic prefix/macro contracts are inherited from pinned PA196; no literal TM runtime claim.'}
(H/'pa196-source-binding-result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:out[k] for k in ['status','candidate_leaves','macro_instances','unchanged_instructions_and_edges','physical_parameters']},indent=2))
