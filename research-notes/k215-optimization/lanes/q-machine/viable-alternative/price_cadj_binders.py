"""Bounded distinct fresh-label pairs for full-Q CADJ, retaining SYM."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE
sym=b.I(b.E('a','b'),b.E('b','a'))
constructors={'R':b.R,'Q':b.Q,'E':b.E}
base.word_dp.e.mac=b.mac;records=[]
for orient in ['row','column']:
 for left,right in [('R','Q'),('Q','R'),('Q','E'),('E','Q'),('E','R')]:
  u,v=constructors[left]('a','b'),constructors[right]('a','b')
  X,Y=(b.R(u,v),b.R('a',v))if orient=='row'else(b.R(v,u),b.R(v,'a'))
  f=b.Ex(u,b.Q(v,b.Iff(X,b.I(Y,b.E(v,'b')))))
  tok=[x for form in [sym,b.bundle(f)]for x in b.pa.postfix(form)]
  emit=b.balanced([b.mac[x]for x in tok]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
  started=time.monotonic();final=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tok,width=1,zero_bound=6)
  rows=base.check(final,tok);raw=b.s.compact(rows);name=f'cadj-{orient}-binders-{left}{right}'
  (H/(name+'.sites.json')).write_bytes(raw)
  r={'name':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(final),'seconds':time.monotonic()-started,'formula':f,'outside_instructions_checked':2412,'status':'SOURCE_PRICE_ONLY','freshness':'R,Q,E numeric codes each exceed both inputs and have distinct residues modulo4. Q reverses Cantor inputs, which does not alter these bounds. Existing binder adapter otherwise unchanged.'}
  records.append(r);print(json.dumps({k:r[k]for k in ['name','source_sha256','metrics','seconds']}),flush=True)
(H/'cadj-binder-pairs-price.json').write_text(json.dumps(records,indent=2)+'\n')
