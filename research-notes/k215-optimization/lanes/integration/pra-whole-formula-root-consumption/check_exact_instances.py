"""Root source check for exact applications of the reviewed PRA CompareR theorem.
No packet expansion, source mutation, or native/kernel replay.
"""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import ast, hashlib, json, time, argparse
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
BASE='lanes/integration/pra-proof-translation-technique-review/ui-normal-form-consumer/'
PINS={
 BASE+'pra-ui-normal-form-consumer-v2.txt':'cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4',
 BASE+'pra-positive-alpha-comparison-corollary-v2.txt':'c6fbb6f3e8fb7566441dd35ecb65e4190ce1e4d7e457a6ad57b7717272b5d8b6',
 'lanes/integration/pra-ui-normal-form-independent-review/review.txt':'4ad6c23dd52bb40d0e5dea83c53d5252dd945edc01375525c92470ffc312c5e8',
 'lanes/integration/pra-ui-normal-form-independent-review/review-original.txt':'fa4beb87730b4accd3a1543e134943ee574a81cdbe391e0aa6eb2a0ce4fae31d',
 'lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/review_v2.py':'b6060acb13fa55defc865b9b9b53d5f9814e004da31f9a77c4fb6a8e221cb369',
 'lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/receipt-v2.json':'c14c5c77b94ac21152935190437418a66877e31f3a7cdeb0f0d1a375254aa412',
 'lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/binding-dag-v2.json':'61e4446ca12c028ee070325f9da5ab127676c4af177fd6767c6893e6f1733491',
 'lanes/integration/q-old-output-pt-source-review/review_source_v2.py':'9d15f4b84a42a033834fb01e20d41af8c19727c4ac7b36486938ae5b71845a1c',
}
def main():
 start=time.monotonic()
 checked={}
 for name,pin in PINS.items():
  raw=(ROOT/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin,name
  checked[name]={'sha256':pin,'bytes':len(raw)}
 # Execute only the inspected raw-source ancestry and complete formula reconstruction.
 # Stop at the first export roots assignment, well before output operations.
 src=ROOT/'lanes/integration/q-old-output-pt-source-review/review_source_v2.py'
 nodes=[]
 for node in ast.parse(src.read_text()).body:
  if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='roots' for t in node.targets):break
  nodes.append(node)
 else:raise AssertionError('raw source boundary absent')
 env={'__file__':str(src)}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),str(src),'exec'),env)
 terms=env['t'];ar=env['ar'];cr=env['cr']
 # Independent full binder-stack canonicalizer. Unlike the independent review,
 # the memo key keeps every ancestor, not only nearest relevant free-label depths.
 pool={};cnodes=[]
 def intern(row):
  if row not in pool:
   assert len(pool)<50000
   pool[row]=len(cnodes);cnodes.append(row)
  return pool[row]
 def label(i):
  r=terms[i];assert len(r)==2 and r[0]=='NUM' and type(r[1]) is int and r[1]>0
  return r[1]
 @lru_cache(None)
 def canon(i,stack=()):
  assert 0<=i<len(terms)
  row=terms[i]
  if row[0]=='NUM':
   assert row==('NUM',1)
   return intern(('F',))
  assert len(row)==3 and row[0] in ('R','I','Q')
  assert all(type(j) is int and 0<=j<i for j in row[1:])
  if row[0]=='R':
   def operand(j):
    v=label(j)
    return ('bound',stack.index(v)) if v in stack else ('free',v)
   return intern(('R',operand(row[1]),operand(row[2])))
  if row[0]=='I':return intern(('I',canon(row[1],stack),canon(row[2],stack)))
  return intern(('Q',canon(row[2],(label(row[1]),)+stack)))
 source_ids=[6617,6649,6716,6756,6798,6875,6941,7015,7161,7244,7355]
 target_ids=[297,329,396,436,478,555,621,695,841,924,1035]
 requests=[('Gamma'+str(k),ar(s),cr(t),s,t) for k,(s,t) in enumerate(zip(source_ids,target_ids))]
 requests += [('P0',ar(7385),cr(1065),7385,1065),('output_PT',ar(7457),cr(1111),7457,1111),('input_PS_opposite_direction',cr(1071),ar(7436),1071,7436),('whole_U',ar(18676),cr(4047),18676,4047)]
 result=[]
 for name,a,b,s,t in requests:
  ca,cb=canon(a),canon(b);assert ca==cb,name
  result.append({'name':name,'source_position':s,'target_position':t,'source_canonical':ca,'target_canonical':cb,'exact_equal':True})
  assert canon.cache_info().currsize<50000 and time.monotonic()-start<24
 # These controls use newly built tiny trees, never a producer alpha comparator.
 Q,R,I,N=env['Q'],env['R'],env['I'],env['N']
 assert canon(Q(1,I(R(1,2),N(1))))==canon(Q(3,I(R(3,2),N(1))))
 assert canon(Q(1,Q(1,R(1,2))))==canon(Q(3,Q(4,R(4,2))))
 assert canon(Q(1,Q(1,R(1,2))))!=canon(Q(3,Q(4,R(3,2))))
 assert canon(R(1,2))!=canon(R(2,1)) and canon(N(1))!=canon(R(1,1))
 rejected=[]
 for tag,j in [('zero binder',Q(0,R(2,3))),('zero first operand',R(0,2)),('zero second operand',R(2,0)),('R00',R(0,0)),('false0',N(0))]:
  try:canon(j)
  except AssertionError:rejected.append(tag)
  else:raise AssertionError('invalid carrier admitted: '+tag)
 prior=json.loads((ROOT/'lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/receipt-v2.json').read_text())
 assert [(x['name'],x['source_position'],x['target_position']) for x in result]==[(x['name'],x['source_position'],x['target_position']) for x in prior['comparisons']]
 # Independently validate stored compact equality DAG and its forward references.
 dag=json.loads((ROOT/'lanes/integration/q-old-output-gamma01-independent-review/whole-binding-review/binding-dag-v2.json').read_text())
 for i,row in enumerate(dag['nodes']):
  if row[0]=='F':assert row==['F',1]
  elif row[0]=='R':
   assert len(row)==3
   for tag,v in row[1:]:assert tag in ('bound','free') and type(v) is int and v>=(1 if tag=='free' else 0)
  else:
   assert row[0] in ('I','Q') and len(row)==(3 if row[0]=='I' else 2)
   assert all(type(k) is int and 0<=k<i for k in row[1:])
 assert len(dag['comparison_roots'])==15 and all(a==b for a,b in dag['comparison_roots'].values())
 elapsed=time.monotonic()-start;assert elapsed<24.5
 report={'status':'ROOT_EXACT_ALL15_POSITIVE_BINDING_PASS','utc':datetime.now(timezone.utc).isoformat(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':checked,'raw_source_inputs':env['inputs'],'comparisons':result,'algorithm':'full lexical binder-stack canonicalization with exact hash-consed tuples; hashes are not the equality decision','canonical_nodes':len(cnodes),'cached_contexts':canon.cache_info().currsize,'carrier_rejections':rejected,'positive_controls':['label1 binder and literal false1 kept separate','nearest shadowed binder'],'inequality_controls':['outer versus inner binder','ordered relation operands','false1 versus R11'],'seconds':elapsed,'packet_expansion':False,'kernel_build':False,'scope':'Exact source instances for the separately reviewed conventional PRA CompareR theorem; this finite check alone is not a proof of that theorem.'}
 ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
 if args.receipt:
  path=HERE/args.receipt;assert path.parent.resolve()==HERE
  with path.open('x',encoding='utf-8') as f:json.dump(report,f,indent=2);f.write('\n')
 print(json.dumps({k:report[k] for k in ['status','seconds','canonical_nodes','cached_contexts','carrier_rejections']}))
if __name__=='__main__':main()
