"""Conditional Q complement-adjunction source price, no strength acceptance."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE
sym=b.I(b.E('a','b'),b.E('b','a'))
u,v=b.R('a','b'),b.E('a','b')
f=b.Ex(u,b.Q(v,b.Iff(b.R(u,v),b.I(b.R('a',v),b.E(v,'b')))))
forms=[sym,b.bundle(f)]
tok=[x for form in forms for x in b.pa.postfix(form)]
emit=b.balanced([b.mac[x]for x in tok]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
base.word_dp.e.mac=b.mac
start=time.monotonic();final=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tok,width=1,zero_bound=6)
rows=b.s.sites(final);g=b.s.graph_intervals(rows)
canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([b.mac[x]for x in tok])})
assert b.pa.flat(final)==b.pa.flat(canonical)
assert g==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
old=b.s.graph_intervals(b.pa.rows);d=len(rows)-len(b.pa.rows)
def mp(i):return i if i<2258 else i+d if i>=3658 else 2258
for i in list(range(2258))+list(range(3658,len(b.pa.rows))):
 j=mp(i);assert rows[j][1:]==b.pa.rows[i][1:]
 assert g[j][0]==old[i][0]and g[j][1]==[mp(k)for k in old[i][1]]
raw=b.s.compact(rows);(H/'cadj-computed-binders.sites.json').write_bytes(raw)
r={'status':'CONDITIONAL_SOURCE_PRICE_ONLY','source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(final),'raw_metrics':b.s.metrics(tree),'outside_instructions_checked':2412,'seconds':time.monotonic()-start,'theory_formula':f,'stack_heads':9,'scope':'No allocation. CADJ+IRR lower AS interpretation and raw-E neighborhood adapter proposed; upper Q interpretation remains an explicit open obligation.'}
(H/'cadj-price-report.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k]for k in('status','source_sha256','metrics','seconds')}))
