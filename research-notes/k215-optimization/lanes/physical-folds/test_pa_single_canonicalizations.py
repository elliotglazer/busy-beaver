from pathlib import Path
import sys,json,subprocess,concurrent.futures,time
P=Path(__file__).parent;sys.path.insert(0,str(P));import pa_context as e
R=json.loads((P/'pa196-canonical-leaves-patches.json').read_text());jobs=[]
for r in R['skipped']:
 if len(r['actions'])!=1:continue
 key=tuple(r['row']);T=dict(e.T);T[key]=tuple(r['actions'][0]);name=f'pa196-single-{key[0]}-{key[1]}';table=P/(name+'.tm');table.write_bytes(e.b.table_bytes(T,start=74));jobs.append((name,table,key,r['actions'][0]))
checker=P.parent/'integration/check_pa_candidate.py';source=e.BASE/'sites196.json'
def work(job):
 name,table,key,act=job;out=P/(name+'-runtime.json');r=subprocess.run([sys.executable,str(checker),'--source',str(source),'--table',str(table),'--output',str(out)],capture_output=True,text=True);data=json.loads(out.read_text())if out.exists()else {'status':'PROCESS_FAIL','stderr':r.stderr};return {'row':key,'action':act,'status':data['status'],'cases':data.get('cases_checked'),'startup_steps':data.get('startup_steps'),'first_failure':data.get('failures',[])[:1]}
results=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=2)as ex:
 for result in ex.map(work,jobs):results.append(result);print(json.dumps(result),flush=True)
(P/'pa196-single-canonicalization-results.json').write_text(json.dumps(results,indent=2)+'\n')
