from pathlib import Path
HERE=Path(__file__).resolve().parent
for tag in ['01','10','11']:
 program=(HERE/'two_rotations.py').read_text(encoding='utf-8-sig')
 override=f"""
BASE=HERE/'pa-core-{tag}.json'
raw=BASE.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={{}};boundary.cache_clear();bounds.cache_clear();root=convert(t)
"""
 program=program.replace('baseN=N.copy();',override+'\nbaseN=N.copy();').replace("v['dag_nodes']<=203","v['dag_nodes']<=201").replace("v['dag_nodes']>=202","v['dag_nodes']>=200").replace("'two-rotation-",f"'pa-v{tag}-rotation-").replace("'two-rotations-result.json'",f"'pa-v{tag}-rotation-result.json'")
 print('VARIANT',tag,flush=True)
 exec(compile(program,f'pa_variant{tag}','exec'),{'__file__':str(HERE/'two_rotations.py'),'__name__':'__main__'})
