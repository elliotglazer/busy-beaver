from pathlib import Path
HERE=Path(__file__).resolve().parent
for i in [0,1,2]:
 program=(HERE/'two_rotations.py').read_text(encoding='utf-8-sig')
 override=f"""
BASE=HERE/'pa-two-rotation-{i}.json'
raw=BASE.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={{}};boundary.cache_clear();bounds.cache_clear();root=convert(t)
"""
 program=program.replace('baseN=N.copy();',override+'\nbaseN=N.copy();').replace("v['dag_nodes']<=203","v['dag_nodes']<=200").replace("v['dag_nodes']>=202","v['dag_nodes']>=199").replace("'two-rotation-",f"'pa-round2-{i}-").replace("'two-rotations-result.json'",f"'pa-round2-{i}-result.json'")
 print('SEED',i,flush=True)
 exec(compile(program,f'pa_round2_{i}','exec'),{'__file__':str(HERE/'two_rotations.py'),'__name__':'__main__'})
