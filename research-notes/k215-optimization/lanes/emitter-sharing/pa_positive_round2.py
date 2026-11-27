from pathlib import Path
HERE=Path(__file__).resolve().parent
base=(HERE/'two_rotations.py').read_text(encoding='utf-8-sig')
for ri in range(2):
 override=f"""
BASE=HERE/'pa-positive-rotation-{ri}.json'
raw=BASE.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={{}};boundary.cache_clear();bounds.cache_clear();root=convert(t)
"""
 program=base.replace('baseN=N.copy();',override+'\nbaseN=N.copy();').replace("v['dag_nodes']<=203","v['dag_nodes']<=201").replace("v['dag_nodes']>=202","v['dag_nodes']>=200").replace("'two-rotation-",f"'pa-positive-round2-{ri}-").replace("'two-rotations-result.json'",f"'pa-positive-round2-{ri}-result.json'")
 exec(compile(program,'pa_positive_round2','exec'))
