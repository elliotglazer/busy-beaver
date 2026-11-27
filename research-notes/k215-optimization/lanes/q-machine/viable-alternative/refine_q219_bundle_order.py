"""Refine only the two best distinct bundle-order layouts."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE;base.word_dp.e.mac=b.mac
sym=b.I(b.E('a','b'),b.E('b','a'))
source=json.loads((H/'q219-bundle-order-price.json').read_text());out=[]
def imm(x):return tuple(map(imm,x))if isinstance(x,list)else x
for order in['TEM','ETM']:
 r=next(x for x in source if x['order']==order);tree=b.s.tree(json.loads((H/r['source']).read_text()));tokens=[t for f in[sym,imm(r['bundle'])]for t in b.pa.postfix(f)];length=sum(b.sp.size(b.mac[x])for x in tokens)
 start=time.monotonic()
 try:
  tree=base.word_dp.optimize(tree,2258,2258+length,tokens,width=3,zero_bound=6)
  rows=base.check(tree,tokens);raw=b.s.compact(rows);name='q219-bundle-'+order+'-width3.sites.json';(H/name).write_bytes(raw)
  z={'order':order,'source':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'status':'SOURCE_PRICE_ONLY'}
 except(RuntimeError,ValueError)as e:z={'order':order,'status':'BOUNDED_STOP','error':str(e),'seconds':time.monotonic()-start}
 out.append(z);print(json.dumps(z),flush=True)
(H/'q219-bundle-order-refined.json').write_text(json.dumps(out,indent=2)+'\n')
