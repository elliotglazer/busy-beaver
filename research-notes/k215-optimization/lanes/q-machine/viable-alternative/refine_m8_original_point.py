"""One bounded regrouping pass over the exact normalized m8 word."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE;base.word_dp.e.mac=b.mac
r=json.loads((H/'m8-mutual-original-point-price.json').read_text());original=b.s.tree(json.loads((H/'m8-mutual-original-point.sites.json').read_text()));tree=original
imm=lambda x:tuple(imm(a)for a in x)if isinstance(x,list)else x
stages=[];start=time.monotonic()
for name,width in[('h5',3),('bundle',2)]:
 lo,hi=r[name+'_span'];tok=b.pa.postfix(imm(r[name+'_formula']))
 try:tree=base.word_dp.optimize(tree,lo,hi,tok,width=width,zero_bound=6);stages.append({'stage':name,'width':width,'status':'PASS'})
 except(RuntimeError,ValueError)as e:stages.append({'stage':name,'width':width,'status':'BOUNDED_STOP','reason':str(e)})
rows=b.s.sites(tree);assert b.pa.flat(tree)==b.pa.flat(original)
assert b.s.graph_intervals(rows)==b.s.graph_intervals(b.s.sites(original))==b.s.graph_arithmetic(rows)[0]
raw=b.s.compact(rows);(H/'m8-mutual-original-point-refined.sites.json').write_bytes(raw)
z={'status':'M8_CONDITIONAL_SOURCE_PRICE_ONLY','source_sha256':hashlib.sha256(raw).hexdigest(),'parent_source_sha256':r['source_sha256'],'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'stages':stages,'same_full_word_and_CFG':True,'scope':'Exact normalized h5 and original single-E CADJ source regrouping only; no allocation or semantic promotion.'}
(H/'m8-mutual-original-point-refined-price.json').write_text(json.dumps(z,indent=2)+'\n');print(json.dumps(z))
