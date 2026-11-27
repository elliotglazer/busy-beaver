"""Bounded diagnostic for consuming decoded positive Parse_H records as syntax.
No numeric decoder, proof producer, or primitive proof expansion is used.
"""
from pathlib import Path
from collections import Counter
from datetime import datetime,timezone
import hashlib,json
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
PINS={
 'lanes/logical-basis/bb195-metatheory/positive-freshening-semantic-certificate.txt':'97315d49da640e8151dc0fc66ceda664ccdf468bd0ef631176cb07bad0df46fe',
 'lanes/q-machine/viable-alternative/positive-raw-parser-certificate-construction.txt':'7c76756af9d52064cb8254940f1b146990e4827fccc8781dfeb5c7f0e6527d51',
 'lanes/k-schema/viable-alternative/build_native_recursive_example.py':'03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'}
for f,h in PINS.items():assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==h

def pair(a,b):return (a+b)*(a+b+1)//2+b

def encode(a):
 if a[0]=='F':return 1
 if a[0]=='R':v=4*pair(a[1],a[2])+1
 elif a[0]=='I':v=4*pair(encode(a[1]),encode(a[2]))
 else:
  assert a[0]=='Q';v=4*pair(encode(a[2]),a[1])+2
 assert v.bit_length()<=1024 # Bounded diagnostic only.
 return v

def consume(c,H,rows):
 assert type(c) is int and c>=1 and H>=1
 s=len(rows);assert 1<=s<=c.bit_length()
 values=[];used=Counter()
 for i,row in enumerate(rows):
  assert len(row)==8 and all(type(x) is int and x>=0 for x in row)
  tag,code,u,v,left,right,parent,reserved=row
  assert 1<=code<=c and reserved==0
  assert parent==s if i==s-1 else i<parent<s
  if tag==0:
   assert code==1 and (u,v,left,right)==(0,0,0,0);a=('F',)
  elif tag==1:
   assert 1<=u<H and 1<=v<H and max(u,v)<=c
   assert left==right==0;a=('R',u,v)
  elif tag==3:
   assert u==v==0 and left<i and right<i and left!=right
   assert rows[left][6]==i and rows[right][6]==i
   used[left]+=1;used[right]+=1;a=('I',values[left],values[right])
  elif tag==4:
   assert 1<=u<H and u<=c and v==right==0 and left<i
   assert rows[left][6]==i
   used[left]+=1;a=('Q',u,values[left])
  else:raise AssertionError('Tag outside the R-only positive grammar')
  assert encode(a)==code
  values.append(a)
 assert used==Counter({i:1 for i in range(s-1)})
 assert rows[-1][1]==c
 return values[-1]

def records(a):
 rows=[]
 def visit(t):
  k=t[0];u=v=left=right=0
  if k=='F':tag=0
  elif k=='R':tag=1;u,v=t[1:]
  elif k=='I':tag=3;left=visit(t[1]);right=visit(t[2])
  else:assert k=='Q';tag=4;u=t[1];left=visit(t[2])
  j=len(rows);rows.append([tag,encode(t),u,v,left,right,0,0])
  if tag in (3,4):rows[left][6]=j
  if tag==3:rows[right][6]=j
  return j
 visit(a);rows[-1][6]=len(rows);return rows

asts=[('F',),('R',1,1),('Q',2,('R',1,2)),
 ('I',('R',1,1),('Q',1,('R',1,2))),
 ('I',('F',),('Q',2,('R',2,1))),
 ('Q',1,('Q',2,('R',1,2))),('Q',2,('Q',3,('R',2,3)))]
for a in asts:assert consume(encode(a),4,records(a))==a
# This literal two-row fixture tests that Q's used child index zero is retained.
fixture=[[1,33,1,2,0,0,1,0],[4,2530,2,0,0,0,2,0]]
assert consume(2530,3,fixture)==('Q',2,('R',1,2))
negatives=[]
for name,c,H,r in [
 ('raw_E_atom',35,3,[[2,35,1,2,0,0,1,0]]),
 ('zero_label_R_alias',1,3,[[1,1,0,0,0,0,1,0]]),
 ('zero_code_Top',0,3,[[0,0,0,0,0,0,1,0]]),
 ('wrong_binder_field',2530,3,[[1,33,1,2,0,0,1,0],[4,2530,1,0,0,0,2,0]]),
 ('lost_used_child_zero',2530,3,[[1,33,1,2,0,0,1,0],[4,2530,2,0,1,0,2,0]]),
 ('output_H_not_enlarged',11718,3,records(('Q',3,('R',2,3))))]:
 try:consume(c,H,r)
 except AssertionError:negatives.append(name)
 else:raise AssertionError(('Bad intake accepted',name))
assert consume(11718,4,records(('Q',3,('R',2,3))))==('Q',3,('R',2,3))
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_PARSE_TO_RETAINED_AST_DIAGNOSTIC_PASS',
 'source_pins':PINS,'positive_fixtures':len(asts)+2,'negative_controls':negatives,
 'used_zero_child_fixture':fixture,'scope':'Decoded positive R-only occurrence tables are consumed by tags, not re-decoded numbers. This is a bounded standard-model diagnostic, not packed-table totality or kernel verification.'}
(HERE/'positive-parse-retained-ast-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
