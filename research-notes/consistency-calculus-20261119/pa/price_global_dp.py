from pathlib import Path
import sys,json,time,hashlib
ROOT=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes')
sys.path.insert(0,str(OLD/'formula-encoding'/'pa196-backend'))
sys.path.insert(0,str(OLD/'physical-folds'))
import baseline as e
from pa_word_dp import optimize
from ci1_tail_guard import ci1_bad_sites
records=[]
for lo,hi in [(503,2258),(2258,3658),(503,3658)]:
    toks=tuple(k for k,_,_ in e.tokenize(e.tree,lo,hi));began=time.monotonic();r={'span':[lo,hi],'tokens':len(toks)}
    try:
        t=optimize(e.tree,lo,hi,toks,width=1,zero_bound=6);rows=e.s.sites(t)
        assert e.flat(t)==e.flat(e.tree)
        assert e.s.graph_intervals(rows)==e.s.graph_intervals(e.rows)
        r.update(status='SOURCE_PASS',metrics=e.s.metrics(t),ci1_bad=len(ci1_bad_sites(rows)))
        raw=e.s.compact(rows);name=f'global-dp-{lo}-{hi}.sites.json';(ROOT/name).write_bytes(raw)
        r.update(file=name,sha256=hashlib.sha256(raw).hexdigest())
    except Exception as ex:r.update(status='BOUNDED_SEARCH_FAILURE',error=repr(ex))
    r['seconds']=time.monotonic()-began;records.append(r);print(json.dumps(r),flush=True)
(ROOT/'global-dp-results.json').write_text(json.dumps(records,indent=2)+'\n')
