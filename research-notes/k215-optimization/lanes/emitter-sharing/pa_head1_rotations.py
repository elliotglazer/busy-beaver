from pathlib import Path
HERE=Path(__file__).resolve().parent
base=(HERE/'two_rotations.py').read_text(encoding='utf-8-sig')
for label in ['contra-acb','dual-bac','dual-cab']:
 override=f"""
BASE=HERE.parent/'formula-encoding/pa196-backend'/'pa-round2-0-0-h5swap-h1-{label}.json'
raw=BASE.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={{}};boundary.cache_clear();bounds.cache_clear();root=convert(t)
"""
 program=base.replace('baseN=N.copy();',override+'\nbaseN=N.copy();').replace("v['dag_nodes']<=203","v['dag_nodes']<=198").replace("v['dag_nodes']>=202","v['dag_nodes']>=197").replace("'two-rotation-",f"'pa-h1-{label}-rotation-").replace("'two-rotations-result.json'",f"'pa-h1-{label}-rotation-result.json'")
 exec(compile(program,'pa_head1_rotations','exec'))
