from pathlib import Path
HERE=Path(__file__).resolve().parent
program=(HERE/'two_rotations.py').read_text(encoding='utf-8-sig')
override="""
BASE=HERE.parent/'formula-encoding'/'pa196-backend'/'pa-k-positive.json'
raw=BASE.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={};boundary.cache_clear();bounds.cache_clear();root=convert(t)
"""
program=program.replace('baseN=N.copy();',override+'\nbaseN=N.copy();').replace("v['dag_nodes']<=203","v['dag_nodes']<=202").replace("v['dag_nodes']>=202","v['dag_nodes']>=201").replace("'two-rotation-","'pa-positive-rotation-").replace("'two-rotations-result.json'","'pa-positive-rotations-result.json'")
exec(compile(program,'pa_positive_rotations','exec'))
