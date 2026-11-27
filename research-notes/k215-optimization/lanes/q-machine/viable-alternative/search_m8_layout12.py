"""At most twelve equivalent m8 orientation/bundle layouts, existing caps unchanged."""
import itertools,json,time,hashlib,sys,subprocess
from pathlib import Path
import price_adjunction as base
b=base.b;H=base.HERE;base.word_dp.e.mac=b.mac
W=H.parents[2];OUT=H/'m8-layout12';OUT.mkdir(exist_ok=True)
u=b.E('a','b');v=b.R('a','b');X=b.R(u,v);Y=b.R('a',v);point=b.E(v,'b')
theory=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,point),X),b.I(X,b.I(Y,point)))))
parts={'E':b.eq_vac,'M':b.mem_vac,'T':theory};oldg=b.s.graph_intervals(b.pa.rows)
orders=['TEM']+[''.join(x)for x in itertools.permutations('EMT')if ''.join(x)!='TEM']
requests=[(orient,order)for order in orders for orient in[0,1]];assert len(requests)==12
records=[];began=time.monotonic()
for orient,order in requests:
 name=f'h{orient}-{order}';record={'name':name,'orientation':orient,'order':order};start=time.monotonic()
 A,B=b.E('a','b'),b.E('b','a')
 if orient:A,B=B,A
 h5=b.N(b.Q('b',b.I(A,b.N(B))))
 a,c,d=[parts[k]for k in order];bundle=b.N(b.I(a,b.I(c,b.N(d))))
 ht=b.pa.postfix(h5);bt=b.pa.postfix(bundle);hl=sum(b.sp.size(b.mac[x])for x in ht);bl=sum(b.sp.size(b.mac[x])for x in bt);blo=2258+hl-231
 he=b.balanced([b.mac[x]for x in ht]);be=b.balanced([b.mac[x]for x in bt]);canonical=b.sp.apply_closed_splices(b.pa.tree,{(1677,1908):he,(2258,3658):be});tree=canonical
 for lo,hi,tokens,width in[(1677,1677+hl,ht,2),(blo,blo+bl,bt,1),(1677,1677+hl,ht,3),(blo,blo+bl,bt,2)]:
  try:tree=base.word_dp.optimize(tree,lo,hi,tokens,width=width,zero_bound=6)
  except(RuntimeError,ValueError)as ex:record.setdefault('bounded_stops',[]).append(str(ex))
 rows=b.s.sites(tree);g=b.s.graph_intervals(rows)
 assert b.pa.flat(tree)==b.pa.flat(canonical)
 assert g==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
 edits=[(1677,1908,hl),(2258,3658,bl)]
 def mp(i):return i+sum(n-(z-a)for a,z,n in edits if z<=i)
 def target(i):
  for a,z,n in edits:
   if a<=i<z:assert i==a
  return mp(i)
 outside=0
 for i,(ef,ds)in enumerate(oldg):
  if any(a<=i<z for a,z,n in edits):continue
  assert rows[mp(i)][1:]==b.pa.rows[i][1:]and g[mp(i)]==[ef,[target(k)for k in ds]];outside+=1
 raw=b.s.compact(rows);source=OUT/(name+'.sites.json');source.write_bytes(raw);digest=hashlib.sha256(raw).hexdigest()
 record.update(status='SOURCE_WORD_CFG_PASS',source=str(source),source_sha256=digest,metrics=b.s.metrics(tree),outside_checked=outside,h5=h5,bundle=bundle,seconds=time.monotonic()-start)
 if orient==0 and order=='TEM':
  assert digest=='91a848412780d2262efc8dfade1a5e2fedfcbef6a5227eb5bd170b7cce2db512'
  allocation=H/'allocation-m8-mutual-original-point/allocation.json'
 else:
  outdir=OUT/(name+'-allocation')
  result=subprocess.run([sys.executable,'-X','utf8','-B',str(W/'lanes/integration/allocate_pa196_immutable.py'),'--source',str(source),'--output',str(outdir),'--engine',str(W/'lanes/q-machine/pa-q-startup-protected-rows.json'),'--limit','3','--fresh','100'],capture_output=True,text=True,timeout=20)
  assert result.returncode==0,(name,result.stdout,result.stderr);allocation=outdir/'allocation.json'
 ar=json.loads(allocation.read_text());assert ar['source_sha256']==digest
 record.update(allocation=str(allocation),allocation_status=ar['status'],states=ar.get('states'),new_nodes=ar.get('new_nodes'),fixed_nodes=ar.get('fixed_nodes'))
 records.append(record)
 (OUT/'results.json').write_text(json.dumps({'status':'BOUNDED_BATCH_IN_PROGRESS','variants_completed':len(records),'elapsed_seconds':time.monotonic()-began,'records':records},indent=2)+'\n')
 print(json.dumps({k:record[k]for k in['name','source_sha256','metrics','states','seconds']}),flush=True)
(OUT/'results.json').write_text(json.dumps({'status':'BOUNDED_BATCH_COMPLETE','variants_completed':12,'elapsed_seconds':time.monotonic()-began,'records':records,'scope':'All original logical/theory components retained. Only normalized mutual witness orientation and three-way bundle order vary. No guards/quantifier changes. Actual source and allocation receipts retained; no runtime implied.'},indent=2)+'\n')
