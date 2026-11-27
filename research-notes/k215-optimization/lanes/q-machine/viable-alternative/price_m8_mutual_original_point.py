"""Conditional m8 full-Q source with mutual-equality witness and original single-E CADJ."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE;base.word_dp.e.mac=b.mac
h5=b.N(b.Q('b',b.I(b.E('a','b'),b.N(b.E('b','a')))))
u=b.E('a','b');v=b.R('a','b');point=b.E(v,'b');X=b.R(u,v);Y=b.R('a',v)
theory=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,point),X),b.I(X,b.I(Y,point)))))
bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
ht=b.pa.postfix(h5);bt=b.pa.postfix(bundle)
he=b.balanced([b.mac[x]for x in ht]);be=b.balanced([b.mac[x]for x in bt]);hl=b.sp.size(he);bl=b.sp.size(be)
tree=b.sp.apply_closed_splices(b.pa.tree,{(1677,1908):he,(2258,3658):be});canonical=tree;start=time.monotonic()
tree=base.word_dp.optimize(tree,1677,1677+hl,ht,width=2,zero_bound=6)
blo=2258+hl-(1908-1677)
tree=base.word_dp.optimize(tree,blo,blo+bl,bt,width=1,zero_bound=6)
rows=b.s.sites(tree);g=b.s.graph_intervals(rows)
assert b.pa.flat(tree)==b.pa.flat(canonical)
assert g==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
edits=[(1677,1908,hl),(2258,3658,bl)]
def mp(i):return i+sum(n-(z-a)for a,z,n in edits if z<=i)
def dest(i):
 for a,z,n in edits:
  if a<=i<z:assert i==a
 return mp(i)
old=b.s.graph_intervals(b.pa.rows);outside=0
for i,(ef,ds)in enumerate(old):
 if any(a<=i<z for a,z,n in edits):continue
 assert rows[mp(i)][1:]==b.pa.rows[i][1:]and g[mp(i)]==[ef,[dest(j)for j in ds]];outside+=1
raw=b.s.compact(rows);(H/'m8-mutual-original-point.sites.json').write_bytes(raw)
r={'status':'M8_CONDITIONAL_SOURCE_PRICE_ONLY','source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'outside_original_instructions_checked':outside,'h5_formula':h5,'bundle_formula':bundle,'logical_heads':6,'heads_above_saved_top':8,'h5_span':[1677,1677+hl],'bundle_span':[blo,blo+bl],'scope':'No allocation or runtime. Short equivalent h5=N(Q_b(E(a,b)->N(E(b,a)))) replaces old h5; quantified double-negation adapter pending; separate SYM removed; CADJ point original single E; native reverse-transport adapter awaiting independent review. Exact theory-calculus adapter and m8 command identities must be reviewed before any acceptance.'}
(H/'m8-mutual-original-point-price.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:r[k]for k in['status','source_sha256','metrics','seconds','outside_original_instructions_checked','h5_span','bundle_span']}))
