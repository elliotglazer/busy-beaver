"""Two remaining minimal-implication CADJ matrix orders with ER binders."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE;records=[];base.word_dp.e.mac=b.mac
sym=b.I(b.E('a','b'),b.E('b','a'));u=b.E('a','b');v=b.R('a','b')
X,Y,Z=b.R(u,v),b.R('a',v),b.E(v,'b');B=b.I(b.I(Y,Z),X)
for name,matrix in [('antecedent-only',b.And(b.I(Y,b.I(X,Z)),B)),('conjunct-only',b.And(B,b.I(X,b.I(Y,Z))))]:
 f=b.Ex(u,b.Q(v,matrix));tokens=[t for form in[sym,b.bundle(f)]for t in b.pa.postfix(form)]
 emit=b.balanced([b.mac[t]for t in tokens]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit});start=time.monotonic()
 for width in[1,3]:tree=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tokens,width=width,zero_bound=6)
 rows=base.check(tree,tokens);raw=b.s.compact(rows);out=f'cadj-ER-{name}.sites.json';(H/out).write_bytes(raw)
 r={'source':out,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'formula':f,'status':'SOURCE_PRICE_ONLY','equivalence':'Conjunction commutation or antecedent exchange in X implies(Y implies Z). Both classical propositional equivalences; exact theory retained.'};records.append(r);print(json.dumps({k:r[k]for k in['source','source_sha256','metrics','seconds']}),flush=True)
(H/'cadj-ER-final-matrix-price.json').write_text(json.dumps(records,indent=2)+'\n')
