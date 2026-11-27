"""Bounded sharing search on the exact Q221 formula word."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE
source=H/'q221-width3.sites.json';original=b.s.tree(json.loads(source.read_text()))
sym=b.I(b.E('a','b'),b.E('b','a'));u=b.E('a','b');v=b.R('a','b')
f=b.Ex(u,b.Q(v,b.Iff(b.R(u,v),b.I(b.R('a',v),b.E(v,'b')))))
tokens=[t for form in [sym,b.bundle(f)]for t in b.pa.postfix(form)]
end=2258+sum(b.sp.size(b.mac[t])for t in tokens)
assert end==len(b.s.sites(original))-154
base.word_dp.e.mac=b.mac
results=[]
for width in [3,4]:
 start=time.monotonic()
 try:
  tree=base.word_dp.optimize(original,2258,end,tokens,width=width,zero_bound=6)
  rows=base.check(tree,tokens);raw=b.s.compact(rows);name=f'q220-warm-width{width}.sites.json';(H/name).write_bytes(raw)
  r={'width':width,'source':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'same_word_and_CFG':True}
 except (RuntimeError,ValueError)as ex:r={'width':width,'status':'BOUNDED_STOP','error':str(ex),'seconds':time.monotonic()-start}
 results.append(r);print(json.dumps(r),flush=True)
(H/'q220-warm-width-price.json').write_text(json.dumps(results,indent=2)+'\n')
