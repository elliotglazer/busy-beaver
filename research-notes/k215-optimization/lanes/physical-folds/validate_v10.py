from pathlib import Path
import sys,json,subprocess,concurrent.futures,hashlib
P=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes');O=P/'physical-folds/pa-v10-validation';O.mkdir(exist_ok=True)
checker=P/'physical-folds/pa_v10_checker.py';checker.write_bytes((P/'integration/check_pa_candidate.py').read_bytes())
names=['allocated-pa-v10-2-h5','allocated-pa-v10-3-h5']+[f'allocated-pa-v10-h5-round2-{i}-{j}'for i in[2,3]for j in[0,1]]
def job(name):
 d=P/'emitter-sharing'/name;a=json.loads((d/'allocation.json').read_text());source=Path(a['source']);table=d/'candidate.native.tm';out=O/(name+'.runtime.json');cmd=[sys.executable,str(checker),'--source',str(source),'--table',str(table),'--output',str(out)];r=subprocess.run(cmd,capture_output=True,text=True)
 if not out.exists():return {'name':name,'status':'PROCESS_FAIL','stderr':r.stderr}
 rr=json.loads(out.read_text());return {'name':name,'source':str(source),'table':str(table),'table_sha256':rr['table_sha256'],'runtime':str(out),'status':rr['status'],'states':rr['states'],'cases':rr.get('cases_checked'),'startup':rr.get('startup_steps'),'unread_rows':rr.get('coverage',{}).get('unread_rows'),'failures':rr['failures'][:2]}
results=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=3)as ex:
 for r in ex.map(job,names):results.append(r);print(json.dumps(r),flush=True)
(O/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
