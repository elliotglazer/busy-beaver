from pathlib import Path
import sys,json,hashlib,subprocess,concurrent.futures
P=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes');O=P/'physical-folds/pa-v10-validation';sys.path.insert(0,str(P/'physical-folds'));import pa_context as e
parents=json.loads((O/'summary.json').read_text());jobs=[];box=json.loads((e.BASE/'native-box-protected-rows.json').read_text());boxrows={(r['q'],r['read'])for r in box['rows']}
for parent in parents:
 assert parent['status']=='PASS';name=parent['name'];raw=Path(parent['table']).read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));r=json.loads(Path(parent['runtime']).read_text());read={tuple(k)for k in r['coverage']['read_rows']}|boxrows;pi=lambda q:213 if q==1356 else q;N={(q,b):(w,d,pi(z))for(q,b),(w,d,z)in T.items()if q!=1356};assert all(N[pi(q),b]==(T[q,b][0],T[q,b][1],pi(T[q,b][2]))for q,b in read)
 table=O/(name+'.215.tm');table.write_bytes(e.b.table_bytes(N,start=74));src=Path(parent['source']);tree=e.s.tree(json.loads(src.read_text()));_,p0=e.b.decoder_map(T,tree);_,p1=e.b.decoder_map(N,tree);pm0={p:q for q,ps in p0.items()for p in ps};pm1={p:q for q,ps in p1.items()for p in ps};assert all(pm1[p]==pi(q)for p,q in pm0.items())
 qs=sorted({q for q,b in N});part={q:0 for q in qs};part[254]=-1
 for _ in range(len(qs)+1):
  sig={q:tuple((N[q,b][0],N[q,b][1],part[N[q,b][2]])for b in(0,1))for q in qs};uq={v:i for i,v in enumerate(dict.fromkeys(sig.values()))};np={q:uq[sig[q]]for q in qs};np[254]=-1
  stable=all((part[q]==part[z])==(np[q]==np[z])for q in qs for z in qs);part=np
  if stable:break
 proof={'parent':parent['table_sha256'],'child':hashlib.sha256(table.read_bytes()).hexdigest(),'merge':{1356:213},'preserved_read_rows_including_boxes':len(read),'source_prefixes':len(pm0),'exact_bisimulation_classes':len(set(part.values()))-1};(O/(name+'.fold.json')).write_text(json.dumps(proof,indent=2)+'\n');jobs.append((name,src,table,proof))
def run(job):
 name,source,table,proof=job;report=O/(name+'.215.runtime.json');r=subprocess.run([sys.executable,str(P/'physical-folds/pa_v10_checker.py'),'--source',str(source),'--table',str(table),'--output',str(report)],capture_output=True,text=True);rr=json.loads(report.read_text());return {'name':name,'states':rr['states'],'table':str(table),'sha256':rr['table_sha256'],'status':rr['status'],'cases':rr.get('cases_checked'),'startup':rr.get('startup_steps'),'unread_rows':rr.get('coverage',{}).get('unread_rows'),'bisimulation_classes':proof['exact_bisimulation_classes'],'failures':rr['failures'][:1]}
with concurrent.futures.ThreadPoolExecutor(max_workers=3)as ex:
 results=list(ex.map(run,jobs))
(O/'folded-summary.json').write_text(json.dumps(results,indent=2)+'\n')
for r in results:print(json.dumps(r))
