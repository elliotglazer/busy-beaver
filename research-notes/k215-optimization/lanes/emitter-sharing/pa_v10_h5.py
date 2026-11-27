from pathlib import Path
import sys,json,hashlib,subprocess
HERE=Path(__file__).resolve().parent;P=HERE.parent;sys.path[:0]=[str(HERE),str(P/'formula-encoding/pa196-backend')]
import baseline as e
from pa_retention import examine
reports=[]
for n in [2,3]:
 src=HERE/f'pa-v10-rotation-{n}.json';old=json.loads(src.read_text());rows=[[p,op,{4:5,5:4}.get(arg,arg)if 1677<=i<1908 and op in('CI','CD')else arg]for i,(p,op,arg)in enumerate(old)]
 new=e.s.tree(rows);ast,_=e.parse(new,1677,1908);assert len(ast)==1 and ast[0][0]==e.Nn(e.Q('a',e.Nn(e.E('a','b'))));og=e.s.graph_intervals(old);ng=e.s.graph_intervals(rows);assert ng==e.s.graph_arithmetic(rows)[0]
 assert all(od==nd and (of==nf if not 1677<=i<1908 else True)for i,((of,od),(nf,nd))in enumerate(zip(og,ng)))
 dest=HERE/f'pa-v10-rotation-{n}-h5.json';dest.write_bytes(e.s.compact(rows));out=HERE/f'allocated-pa-v10-{n}-h5';r=examine(dest)
 cmd=[sys.executable,str(P/'integration/allocate_pa196.py'),'--source',str(dest),'--output',str(out),'--limit','5','--fresh','24','--engine',str(P/'physical-folds/pa196-normalized-runtime-rows.json')]
 proc=subprocess.run(cmd,capture_output=True,text=True,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),timeout=20);a=json.loads((out/'allocation.json').read_text())if(out/'allocation.json').exists()else{'status':'ERROR','stderr':proc.stderr[-1000:]}
 r.update({k:a[k]for k in ['status','states','solver_seconds','stderr']if k in a});r['sha256']=hashlib.sha256(dest.read_bytes()).hexdigest();reports.append(r);print(json.dumps({k:r[k]for k in ['source','metrics','new_roles','fixed_states','status','states']if k in r}),flush=True)
 (HERE/'pa-v10-h5-result.json').write_text(json.dumps(reports,indent=2)+'\n')
