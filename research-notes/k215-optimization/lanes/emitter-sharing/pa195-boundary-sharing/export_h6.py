from pathlib import Path
import sys,json,time,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
# Reuse the already checked dictionary/slot helpers without executing its tests.
helper=(H/'slot_parser.py').read_text();ns={"__file__":str(H/'slot_parser.py')};exec(compile(helper.split('forms=[x[0]for x in heads];')[0],str(H/'slot_parser.py'),'exec'),ns)
e=ns['e'];base=ns['base'];slots=ns['slots'];cover=ns['cover'];macros=ns['macros'];heads=ns['heads'];rows0=ns['rows0'];g0=ns['g0'];flat0=ns['flat0'];optimize=ns['optimize']
def replace_paths(q,m,p=''):
 if p in m:return m[p]
 return q if e.s.leaf(q)else(replace_paths(q[0],m,p+'0'),replace_paths(q[1],m,p+'1'))
results=[]
for mask in range(4,5):
 start=time.monotonic();fs=[x[0]for x in heads]
 for j,ix in enumerate([2,3,5]):
  if mask&(1<<j):_,p,(_,q,r)=fs[ix];fs[ix]=e.I(q,e.I(p,r))
 toks=sum((e.postfix(f)for f in fs),());expected=flat0[:503]+sum((e.flat(macros[t])for t in toks),())+flat0[2258:]
 newslots=[(lo,2041 if hi==1988 else hi,p,q)for lo,hi,p,q in slots]
 newslots=[(2041 if lo==1988 else lo,hi,p,q)for lo,hi,p,q in newslots]
 chunksets=[]
 for lo,hi,p,q in newslots:
  chunks,_=cover(expected[lo:hi]);assert chunks is not None,(lo,hi)
  chunksets.append(chunks)
 new=replace_paths(base,{p:e.sp.serial(chunks)for(_,_,p,_),chunks in zip(newslots,chunksets)})
 assert e.flat(new)==expected
 for (lo,hi,p,q),chunks in zip(newslots,chunksets):
  e.mac={str(i):q for i,q in enumerate(chunks)};new=optimize(new,lo,hi,tuple(e.mac),width=1,zero_bound=6)
 e.mac=macros
 rows=e.s.sites(new);g=e.s.graph_intervals(rows);assert g==e.s.graph_arithmetic(rows)[0];assert e.flat(new)==expected
 canonical=e.sp.apply_closed_splices(base,{(503,2258):e.sp.serial([macros[t]for t in toks])});assert g==e.s.graph_intervals(e.s.sites(canonical))
 actual,_=e.parse(new,503,2258);assert[x[0]for x in actual]==fs
 outside=list(range(503))+list(range(2258,len(rows)));assert all(rows[i]==rows0[i]for i in outside);assert all(g[i]==g0[i]for i in outside)
 raw=e.s.compact(rows);metrics=e.s.metrics(new);bad=[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')]
 r={'mask':mask,'metrics':metrics,'boundary_change':[1988,2041],'chunk_lengths':[[len(e.flat(q))for q in chunks]for chunks in chunksets],'source_sha256':hashlib.sha256(raw).hexdigest(),'exact_AST':True,'full_CFG':True,'outside_paths_preserved':True,'CI1_bad':bad,'startup0_path':rows[0][0],'startup50_path':rows[50][0],'seconds':time.monotonic()-start}
 if metrics['dag_nodes']<=183 and metrics['maximum_zero_run']<=6 and not bad:
  dest=H/f'flex-tag-mask{mask}.sites.json';dest.write_bytes(raw);r['saved_source']=str(dest)
 results.append(r);print(json.dumps(r),flush=True)
(H/'h6-export-result.json').write_text(json.dumps({'method':'Retain nine attachment paths; shift only boundary1988 to2041 so the exchanged h6 row ends before the next whole push macro. Existing closed-fragment parser, width1.','results':results},indent=2)+'\n')


