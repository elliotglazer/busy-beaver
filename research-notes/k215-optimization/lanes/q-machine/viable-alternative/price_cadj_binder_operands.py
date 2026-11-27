"""Three fresh-label operand reversals for full-Q CADJ."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE;records=[];base.word_dp.e.mac=b.mac
sym=b.I(b.E('a','b'),b.E('b','a'))
for eu,rv in [(True,False),(False,True),(True,True)]:
 u=b.E('b','a')if eu else b.E('a','b');v=b.R('b','a')if rv else b.R('a','b')
 f=b.Ex(u,b.Q(v,b.Iff(b.R(u,v),b.I(b.R('a',v),b.E(v,'b')))))
 tokens=[t for form in[sym,b.bundle(f)]for t in b.pa.postfix(form)]
 emit=b.balanced([b.mac[t]for t in tokens]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit});start=time.monotonic()
 tree=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tokens,width=1,zero_bound=6)
 rows=base.check(tree,tokens);raw=b.s.compact(rows);name=f'cadj-ER-operand-reverse-{int(eu)}{int(rv)}.sites.json';(H/name).write_bytes(raw)
 r={'source':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'freshness':'Each Cantor orientation exceeds both inputs after x4+tag; E and R residues remain distinct. Bound labels only, so alpha-renaming.'};records.append(r);print(json.dumps(r),flush=True)
(H/'cadj-ER-operand-price.json').write_text(json.dumps(records,indent=2)+'\n')
