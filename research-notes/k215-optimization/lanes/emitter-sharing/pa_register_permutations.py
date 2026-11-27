from pathlib import Path
import sys,json,hashlib,subprocess,time
HERE=Path(__file__).resolve().parent;P=HERE.parent;sys.path.insert(0,str(P/'formula-encoding/pa196-backend'))
import baseline as e
src=P/'formula-encoding/pa196-backend/pa-head-permuted-0.json';old=json.loads(src.read_text());oldg=e.s.graph_intervals(old);oldm=e.s.metrics(e.s.tree(old));reports=[]
for name,pairs in [('swap67',[(6,7)]),('swap45',[(4,5)]),('swap35',[(3,5)]),('swap34',[(3,4)]),('swap45_67',[(4,5),(6,7)])]:
 perm=dict(zip(range(9),range(9)))
 for x,y in pairs:perm[x],perm[y]=perm[y],perm[x]
 assert perm[0]==0 and sorted(perm.values())==list(range(9))
 rows=[[p,op,perm[arg]if op in('CI','CD')else arg]for p,op,arg in old];new=e.s.tree(rows);graph=e.s.graph_intervals(rows);assert graph==e.s.graph_arithmetic(rows)[0] and e.s.metrics(new)==oldm
 for (ef,ds),(newf,newds)in zip(oldg,graph):assert newds==ds and newf==([ef[0],perm[ef[1]]]if ef[0]in('increment','decrement')else ef)
 dest=HERE/f'pa197-register-{name}.json';dest.write_bytes(e.s.compact(rows));out=HERE/f'allocated-pa197-register-{name}'
 cmd=[sys.executable,str(P/'integration/allocate_pa196.py'),'--source',str(dest),'--output',str(out),'--limit','5','--fresh','24','--engine',str(P/'physical-folds/pa196-normalized-runtime-rows.json')]
 r=subprocess.run(cmd,capture_output=True,text=True,creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),timeout=20)
 result=json.loads((out/'allocation.json').read_text())if(out/'allocation.json').exists()else{'status':'ERROR','stderr':r.stderr[-1000:]}
 rec={'name':name,'permutation':perm,'source_sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'DAG_invariant':True,'full_CFG_renaming_verified':True,'zero_initial_frame_preserved':True,**{k:result[k]for k in ['status','states','new_nodes','fixed_states','timeout','solver_seconds','stderr']if k in result}}
 reports.append(rec);print(json.dumps(rec),flush=True)
 (HERE/'pa-register-permutations-result.json').write_text(json.dumps(reports,indent=2)+'\n')

