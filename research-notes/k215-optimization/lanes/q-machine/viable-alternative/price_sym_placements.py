"""Move only the added SYM emission among full-Q logical heads."""
import json,time,hashlib
import price_adjunction as base
b=base.b;H=base.HERE;base.word_dp.e.mac=b.mac
sym=b.I(b.E('a','b'),b.E('b','a'));u=b.E('a','b');v=b.R('a','b')
f=b.Ex(u,b.Q(v,b.Iff(b.R(u,v),b.I(b.R('a',v),b.E(v,'b')))))
st=b.pa.postfix(sym);bt=b.pa.postfix(b.bundle(f));sl=sum(b.sp.size(b.mac[x])for x in st);bl=sum(b.sp.size(b.mac[x])for x in bt)
records=[];oldcfg=b.s.graph_intervals(b.pa.rows)
for index,(lo,hi)in enumerate([(503,786),(1085,1381),(1381,1677),(1677,1908)]):
 head,_=b.pa.parse(b.pa.tree,lo,hi);assert len(head)==1;ht=b.pa.postfix(head[0][0]);tok=st+ht
 assert b.pa.flat(b.sp.serial([b.mac[x]for x in ht]))==b.pa.flat(b.pa.tree)[lo:hi]
 combined=b.balanced([b.mac[x]for x in tok]);bundle=b.balanced([b.mac[x]for x in bt])
 tree=b.sp.apply_closed_splices(b.pa.tree,{(lo,hi):combined,(2258,3658):bundle});canonical=tree;start=time.monotonic()
 try:
  tree=base.word_dp.optimize(tree,lo,lo+sl+hi-lo,tok,width=2,zero_bound=6)
  tree=base.word_dp.optimize(tree,2258+sl,2258+sl+bl,bt,width=2,zero_bound=6)
  rows=b.s.sites(tree);g=b.s.graph_intervals(rows)
  assert b.pa.flat(tree)==b.pa.flat(canonical)
  assert g==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
  edits=[(lo,hi,sl+hi-lo),(2258,3658,bl)]
  def mp(i):return i+sum(n-(z-a)for a,z,n in edits if z<=i)
  def dest(i):
   for a,z,n in edits:
    if a<=i<z:assert i==a
   return mp(i)
  outside=0
  for i,(effect,ds)in enumerate(oldcfg):
   if any(a<=i<z for a,z,n in edits):continue
   assert rows[mp(i)][1:]==b.pa.rows[i][1:]and g[mp(i)]==[effect,[dest(j)for j in ds]];outside+=1
  raw=b.s.compact(rows);name=f'q220-sym-before-{lo}.sites.json';(H/name).write_bytes(raw)
  r={'source':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'before_original_ordinal':lo,'seconds':time.monotonic()-start,'outside_checked':outside,'status':'SOURCE_PRICE_ONLY','scope':'Only full-Q SYM position among seven logical heads changes. Guarded CADJ bundle remains top. Same formulas and m9 stack size, positional extraction indices permuted. No runtime claimed.'}
 except(RuntimeError,ValueError)as ex:r={'before_original_ordinal':lo,'status':'BOUNDED_STOP','error':str(ex),'seconds':time.monotonic()-start}
 records.append(r);print(json.dumps(r),flush=True)
(H/'q220-sym-placement-price.json').write_text(json.dumps(records,indent=2)+'\n')
