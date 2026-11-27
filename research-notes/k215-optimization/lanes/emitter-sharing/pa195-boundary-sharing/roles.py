from pathlib import Path
import sys,json,time,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;ns={"__file__":str(H/'slot_parser.py')};exec(compile((H/'slot_parser.py').read_text().split('forms=[x[0]for x in heads];')[0],str(H/'slot_parser.py'),'exec'),ns)
e=ns['e'];L=H.parent.parent;base=ns['base'];slots=ns['slots'];cover=ns['cover'];macros=ns['macros'];heads=ns['heads'];rows0=ns['rows0'];g0=ns['g0'];flat0=ns['flat0'];optimize=ns['optimize']
manifest=L/'formula-encoding/pa195-boundary-sharing/head-role-manifest.json';data=manifest.read_bytes();spec=json.loads(data)
def tup(x):return tuple(map(tup,x))if isinstance(x,list)else x
results=[];best=[];start=time.monotonic();identity=e.s.tree(json.loads(e.s.compact(rows0)));assert identity==base
for head in spec['heads']:
 lo,hi=head['source_span'];hn=head['head'];assert tup(head['original_AST'])==heads[hn-1][0]
 for v in head['variants']:
  if v['identity']:continue
  if time.monotonic()-start>30:break
  mapping=v['old_role_to_new_role'];regs={'a':5,'b':4,'c':3};rm={regs[k]:regs[val]for k,val in mapping.items()}
  rows=[[p,o,rm.get(a,a) if lo<=i<hi and o in ['CI','CD']else a]for i,(p,o,a)in enumerate(rows0)];direct=e.s.tree(rows)
  word=sum((e.flat(macros[t])for t in v['postfix_tokens']),());expected=flat0[:lo]+word+flat0[hi:];assert e.flat(direct)==expected
  forms=[x[0]for x in heads];forms[hn-1]=tup(v['AST']);f,_=e.parse(direct,503,2258);assert[x[0]for x in f]==forms
  g=e.s.graph_intervals(rows);assert g==e.s.graph_arithmetic(rows)[0];assert all(g[i][1]==g0[i][1]for i in range(len(rows)))
  assert all(rows[i]==list(rows0[i]) for i in list(range(lo))+list(range(hi,len(rows))))
  dm=e.s.metrics(direct);chosen=direct;method='original_shape_operand_rename';price={'direct_metrics':dm};new=base;status='PASS'
  for sl,sh,p,q in slots:
   chunks,_=cover(expected[sl:sh])
   if chunks is None:status='NO_CLOSED_COVER';price['failed_slot']=[sl,sh];break
   e.mac={str(i):q for i,q in enumerate(chunks)}
   try:new=optimize(new,sl,sh,tuple(e.mac),width=1,zero_bound=6)
   except (RuntimeError,ValueError)as ex:status=str(ex);break
  e.mac=macros;price['parser_status']=status
  if status=='PASS':
   rr=e.s.sites(new);gg=e.s.graph_intervals(rr);assert e.flat(new)==expected and gg==g==e.s.graph_arithmetic(rr)[0]
   f,_=e.parse(new,503,2258);assert[x[0]for x in f]==forms
   pm=e.s.metrics(new);price['parser_metrics']=pm
   bad=[i for i,(p,o,a)in enumerate(rr)if o=='CI'and a==1 and p.endswith('000000')]
   if pm['maximum_zero_run']<=6 and not bad and pm['dag_nodes']<dm['dag_nodes']:chosen=new;method='closed_fragment_parser'
  chosenrows=e.s.sites(chosen);cm=e.s.metrics(chosen);raw=e.s.compact(chosenrows);bad=[i for i,(p,o,a)in enumerate(chosenrows)if o=='CI'and a==1 and p.endswith('000000')]
  result={'head':hn,'map':mapping,'inverse_selector':v['new_role_value_from_old_role'],**price,'chosen_method':method,'metrics':cm,'sha256':hashlib.sha256(raw).hexdigest(),'CI1_bad':bad,'exact_AST_word_CFG':True,'startup_paths_unchanged':chosenrows[0][0]==rows0[0][0]and chosenrows[50][0]==rows0[50][0]}
  results.append(result);best.append(((cm['dag_nodes'],hn,tuple(mapping.values())),result,raw));best.sort(key=lambda x:x[0]);best=best[:2]
saved=[]
for rank,(score,result,raw)in enumerate(best):
 if result['metrics']['dag_nodes']<=182 and result['metrics']['maximum_zero_run']<=6 and not result['CI1_bad']:
  dest=H/f'role-best-{rank}.sites.json';dest.write_bytes(raw);saved.append({**result,'source':str(dest)})
report={'manifest_sha256':hashlib.sha256(data).hexdigest(),'baseline_sha256':hashlib.sha256(e.s.compact(rows0)).hexdigest(),'identity_exact':identity==base,'count':len(results),'expected_count':22,'seconds':time.monotonic()-start,'results':results,'saved':saved}
(H/'roles-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
