"""Five bounded equivalent CADJ layouts with retained SYM."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE
sym=b.I(b.E('a','b'),b.E('b','a'))
u,v=b.R('a','b'),b.E('a','b')
def formula(transpose=False,reverse_eq=False,factor=False):
 X=b.R(v,u) if transpose else b.R(u,v)
 Y=b.R(v,'a') if transpose else b.R('a',v)
 Z=b.E('b',v) if reverse_eq else b.E(v,'b')
 matrix=b.And(b.I(b.I(Y,Z),X),b.I(Y,b.I(X,Z))) if factor else b.Iff(X,b.I(Y,Z))
 return b.Ex(u,b.Q(v,matrix))
cases=[('identity',False,False,False),('reverse-equality',False,True,False),('column',True,False,False),('column-reverse-equality',True,True,False),('boolean-factor',False,False,True)]
base.word_dp.e.mac=b.mac
results=[]
for name,t,e,f in cases:
 forms=[sym,b.bundle(formula(t,e,f))]
 tok=[x for form in forms for x in b.pa.postfix(form)]
 emit=b.balanced([b.mac[x]for x in tok]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
 start=time.monotonic();final=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tok,width=1,zero_bound=6)
 rows=base.check(final,tok);raw=b.s.compact(rows);digest=hashlib.sha256(raw).hexdigest()
 if name=='identity':assert digest=='22467b7a1c6d089bcd050783fb07c86f976c91c09126cd7f674d656469c59a15'
 else:(H/('cadj-'+name+'.sites.json')).write_bytes(raw)
 r={'name':name,'source_sha256':digest,'metrics':b.s.metrics(final),'seconds':time.monotonic()-start,'outside_instructions_checked':2412,'theory_formula':forms[-1],'status':'SOURCE_PRICE_ONLY','scope':'Retained SYM; classical propositionally equivalent matrix or global transpose of theory relation. No allocator/runtime or kernel claim.'}
 results.append(r);print(json.dumps({k:r[k]for k in ['name','source_sha256','metrics','seconds']}),flush=True)
(H/'cadj-variants-price.json').write_text(json.dumps(results,indent=2)+'\n')
