from pathlib import Path
import sys,json,time,hashlib,functools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;ns={"__file__":str(H/'slot_parser.py')};exec(compile((H/'slot_parser.py').read_text().split('forms=[x[0]for x in heads];')[0],str(H/'slot_parser.py'),'exec'),ns)
e=ns['e'];base=ns['base'];slots=ns['slots'];patterns=ns['patterns'];macros=ns['macros'];heads=ns['heads'];rows0=ns['rows0'];g0=ns['g0'];flat0=ns['flat0'];optimize=ns['optimize']
fixed=set()
def fix(q,lo=0):
 hi=lo+e.sp.size(q)
 if hi<=1759 or lo>=2068:fixed.update(e.sp.nodes(q));return
 if not e.s.leaf(q):fix(q[0],lo);fix(q[1],lo+e.sp.size(q[0]))
fix(base)
@functools.lru_cache(None)
def cost(seq):return len(set().union(*(e.sp.nodes(q)for q in seq))-fixed)
def covers(word):
 D={len(word):[()]};minlen={len(word):0}
 for i in range(len(word)-1,-1,-1):
  cand=[]
  for w,q in patterns[word[i]]:
   j=i+len(w)
   if j in D and word[i:j]==w:
    cand.extend((q,)+tail for tail in D[j])
  if cand:
   m=min(map(len,cand));cand=list(set(x for x in cand if len(x)<=m+2));cand.sort(key=lambda x:(cost(x),len(x),tuple(-e.sp.size(q)for q in x)));D[i]=cand[:24];minlen[i]=m
 return D.get(0,[])[:3]
def replace(q,mp,p=''):
 if p in mp:return mp[p]
 return q if e.s.leaf(q)else(replace(q[0],mp,p+'0'),replace(q[1],mp,p+'1'))
forms=[x[0]for x in heads];_,p,(_,q,r)=forms[5];forms[5]=e.I(q,e.I(p,r));tokens=sum((e.postfix(f)for f in forms),());expected=flat0[:503]+sum((e.flat(macros[t])for t in tokens),())+flat0[2258:]
canon=e.sp.apply_closed_splices(base,{(503,2258):e.sp.serial([macros[t]for t in tokens])});cg=e.s.graph_intervals(e.s.sites(canon))
start=time.monotonic();results=[];saved=[]
for boundary in [1990,2041]:
 ac=covers(expected[1759:boundary]);bc=covers(expected[boundary:2068]);print(json.dumps({'boundary':boundary,'a_covers':[[e.sp.size(q)for q in x]for x in ac],'b_covers':[[e.sp.size(q)for q in x]for x in bc]}),flush=True)
 for ai,a in enumerate(ac):
  for bi,b in enumerate(bc):
   if time.monotonic()-start>15:break
   mp={slots[5][2]:e.sp.serial(a),slots[6][2]:e.sp.serial(b)};new=replace(base,mp)
   for lo,hi,cc in [(1759,boundary,a),(boundary,2068,b)]:
    e.mac={str(i):q for i,q in enumerate(cc)};new=optimize(new,lo,hi,tuple(e.mac),width=2,zero_bound=6)
   e.mac=macros;rows=e.s.sites(new);g=e.s.graph_intervals(rows);assert e.flat(new)==expected and g==cg==e.s.graph_arithmetic(rows)[0]
   actual,_=e.parse(new,503,2258);assert[x[0]for x in actual]==forms
   outside=list(range(1759))+list(range(2068,len(rows)));assert all(rows[i]==rows0[i]for i in outside)
   m=e.s.metrics(new);bad=[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')];raw=e.s.compact(rows)
   rr={'boundary':boundary,'a_cover':ai,'b_cover':bi,'metrics':m,'CI1_bad':bad,'sha256':hashlib.sha256(raw).hexdigest(),'exact_AST_CFG':True,'outside_paths_unchanged':True}
   if m['dag_nodes']<=182 and m['maximum_zero_run']<=6 and not bad:
    dest=H/f'covers-{boundary}-{ai}-{bi}.sites.json';dest.write_bytes(raw);rr['saved_source']=str(dest);saved.append(rr)
   results.append(rr)
report={'method':'At most3 closed-fragment covers perchangedslot,minimumchunks+2,24 partial cover beam,width2association,15sec total cap;onlyh6exchange atcuts1990and2041','seconds':time.monotonic()-start,'count':len(results),'saved':saved,'results':results}
(H/'alternative-cover-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
