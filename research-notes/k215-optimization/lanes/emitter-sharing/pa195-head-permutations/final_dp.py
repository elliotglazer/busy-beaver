from pathlib import Path
import sys,json,time,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
p=L/'formula-encoding/pa196-backend/pa_word_dp.py';original=p.read_text();assert original.count('time.monotonic()-started>35')==1
bounded=original.replace('time.monotonic()-started>35','time.monotonic()-started>15').replace('DP 35-second cap reached','DP 15-second cap reached');env={};exec(compile(bounded,str(p),'exec'),env);optimize=env['optimize']
base=e.tree;rows0=e.s.sites(base);g0=e.s.graph_intervals(rows0);heads,_=e.parse(base,503,2258);oldforms=[x[0]for x in heads]
probes=[('identity',0,list(range(6))),('best-order',0,[1,2,3,4,5,0]),('best-exchange-order',4,[1,2,3,4,5,0])]
results=[]
for name,mask,order in probes:
 start=time.monotonic();forms=list(oldforms)
 for j,ix in enumerate([2,3,5]):
  if mask&(1<<j):_,p,(_,q,r)=forms[ix];forms[ix]=e.I(q,e.I(p,r))
 target=[forms[i]for i in order];tokens=sum((e.postfix(f)for f in target),())
 try:new=optimize(base,503,2258,tokens,width=1,zero_bound=6)
 except Exception as ex:
  results.append({'name':name,'mask':mask,'order':order,'error':str(ex),'seconds':time.monotonic()-start});continue
 rows=e.s.sites(new);g=e.s.graph_intervals(rows);assert g==e.s.graph_arithmetic(rows)[0];actual,_=e.parse(new,503,2258);assert [x[0]for x in actual]==target
 assert e.flat(new)==e.flat(base)[:503]+sum((e.flat(e.mac[t])for t in tokens),())+e.flat(base)[2258:]
 outside=list(range(503))+list(range(2258,len(rows)))
 assert all(g[i]==g0[i]for i in outside)
 canonical=e.sp.apply_closed_splices(base,{(503,2258):e.sp.serial([e.mac[t]for t in tokens])});assert g==e.s.graph_intervals(e.s.sites(canonical))
 metrics=e.s.metrics(new);ci=[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')];data=e.s.compact(rows);valid=metrics['maximum_zero_run']<=6 and not ci
 r={'name':name,'mask':mask,'order':order,'inverse_original_head_position':[order.index(i)for i in range(6)],'metrics':metrics,'CI1_bad_sites':ci,'valid':valid,'source_sha256':hashlib.sha256(data).hexdigest(),'startup0_unchanged':rows[0][0]==rows0[0][0],'startup50_unchanged':rows[50][0]==rows0[50][0],'startup50_path':rows[50][0],'outside_path_changes':sum(rows[i][0]!=rows0[i][0]for i in outside),'outside_instruction_CFG':True,'exact_forest_AST':True,'canonical_full_CFG':True,'seconds':time.monotonic()-start}
 if valid and metrics['dag_nodes']<182:
  dest=H/(name+'-improved.sites.json');dest.write_bytes(data);r['saved_source']=str(dest)
 results.append(r);print(json.dumps(r),flush=True)
report={'status':'BOUNDED_FINAL_DP_SCREEN','baseline_dag':182,'DP_width':1,'per_probe_seconds_cap':15,'DP_source_sha256':hashlib.sha256(original.encode()).hexdigest(),'only_code_change':'time cap35to15seconds','results':results,'allocated':False}
(H/'final-dp-result.json').write_text(json.dumps(report,indent=2)+'\n')
