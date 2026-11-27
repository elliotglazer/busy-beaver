"""Fresh sum labels reuse the unchanged stack-unpair prefix."""
import json,time,hashlib,sys
import price_adjunction as base
b=base.b;H=base.HERE;sys.path.insert(0,str(H.parent));import binary_parser_core as core
original=dict(b.mac);inc=('CI',1);add=(b.pa.mac['I'][0],core.loop_dec(6,inc))
P=lambda a,c:(a+c)*(a+c+1)//2+c
records=[]
for ou,ov in[(2,1),(1,2)]:
 mac=dict(original);mac['U']=b.sp.serial([add]+[inc]*ou);mac['V']=b.sp.serial([add]+[inc]*ov);b.mac=mac;base.word_dp.e.mac=mac
 cases=0
 for a in range(9):
  for c in range(9):
   for rest in[0,3,9]:
    for key,off in[('U',ou),('V',ov)]:
     final,steps=core.execute(mac[key],[13,c,P(a,rest),23,29,31,0,0,37],100000)
     assert final==[13,a+c+off,rest,23,29,31,0,0,37];cases+=1
 u=('U','a','b');v=('V','a','b');X,Y,Z=b.R(u,v),b.R('a',v),b.E(v,'b')
 f=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,Z),X),b.I(X,b.I(Y,Z)))))
 bundle=b.N(b.I(f,b.I(b.eq_vac,b.N(b.mem_vac))));sym=b.I(b.E('a','b'),b.E('b','a'))
 tokens=[t for form in[sym,bundle]for t in b.pa.postfix(form)]
 emit=b.balanced([mac[t]for t in tokens]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit});start=time.monotonic()
 tree=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tokens,width=1,zero_bound=6);rows=base.check(tree,tokens);raw=b.s.compact(rows);name=f'q218-labels-sum-{ou}-{ov}.sites.json';(H/name).write_bytes(raw)
 r={'source':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'witness_offset':ou,'member_offset':ov,'macro_cases':cases,'metrics':b.s.metrics(tree),'macro_metrics':{k:b.s.metrics(mac[k])for k in['U','V']},'seconds':time.monotonic()-start,'formula':bundle,'status':'SOURCE_PRICE_ONLY','macro_invariant':'Original I prefix extracts stack head a to r6 and tail to r2, preserving r1=b. Transfer loop preserves r1+r6, decreases r6 to0, gives a+b; fixed offset then added. r7 and r6 zero on exit. Other registers untouched.','freshness':'a+b+1 and a+b+2 strictly exceed a,b,0 and are distinct; only CADJ bound labels change. Formula tags unchanged.'};records.append(r)
 print(json.dumps({k:r[k]for k in['source','source_sha256','macro_cases','metrics','seconds']}),flush=True)
(H/'q218-sum-labels-price.json').write_text(json.dumps(records,indent=2)+'\n')
