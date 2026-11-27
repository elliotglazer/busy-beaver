"""One bounded avenue: reorder the three conjuncts of the CADJ guard bundle."""
import json,time,hashlib,itertools
import price_adjunction as base
b=base.b;H=base.HERE;base.word_dp.e.mac=b.mac
sym=b.I(b.E('a','b'),b.E('b','a'));u=b.E('a','b');v=b.R('a','b')
X,Y,Z=b.R(u,v),b.R('a',v),b.E(v,'b')
formula=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,Z),X),b.I(X,b.I(Y,Z)))))
parts={'E':b.eq_vac,'M':b.mem_vac,'T':formula}
records=[]
for order in itertools.permutations('EMT'):
 if order==tuple('EMT'):continue
 a,c,d=[parts[x]for x in order]
 bundle=b.N(b.I(a,b.I(c,b.N(d))))
 tokens=[t for f in[sym,bundle]for t in b.pa.postfix(f)]
 emit=b.balanced([b.mac[t]for t in tokens]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
 start=time.monotonic();tree=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tokens,width=1,zero_bound=6)
 rows=base.check(tree,tokens);raw=b.s.compact(rows);name='q219-bundle-'+''.join(order)+'.sites.json';(H/name).write_bytes(raw)
 r={'order':''.join(order),'source':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'bundle':bundle,'scope':'Full-Q CADJ retained. E=EqVac,M=MemVac,T=CADJ; N(A->(B->N(C))) is their conjunction. Same three conjuncts permuted, no guard or logic removed.'}
 records.append(r);print(json.dumps({k:r[k]for k in['order','source','source_sha256','metrics','seconds']}),flush=True)
(H/'q219-bundle-order-price.json').write_text(json.dumps(records,indent=2)+'\n')
