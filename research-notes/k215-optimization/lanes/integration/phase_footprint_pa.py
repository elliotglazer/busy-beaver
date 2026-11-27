"""Separate exact startup and symbolic runtime footprints. Research analysis only."""
from pathlib import Path
import sys,json,hashlib
import check_pa_candidate as check
original_start=check.start_trace
startup_rows=set()
def traced_start(T,limit=400000,coverage=None):
    return original_start(T,limit,coverage=startup_rows if coverage is not None else None)
check.start_trace=traced_start
check.main()
out=Path(sys.argv[sys.argv.index('--output')+1])
r=json.loads(out.read_text())
runrows=set(map(tuple,r['coverage']['read_rows']))
box=json.loads((check.pa.HERE/'native-box-protected-rows.json').read_text())['rows']
boxrows={(x['q'],x['read'])for x in box}
run_and_box=runrows|boxrows
r['phase_analysis']={'startup_rows':sorted(startup_rows),'runtime_and_box_rows':sorted(run_and_box),'startup_only_rows':sorted(startup_rows-run_and_box),'startup_only_states':sorted({q for q,b in startup_rows}-{q for q,b in run_and_box}),'all_used_states':len({q for q,b in startup_rows|run_and_box}),'analyzer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
r['coverage']['read_rows']=sorted(startup_rows|runrows)
r['coverage']['unread_rows']=[x for x in r['coverage']['unread_rows']if tuple(x)not in startup_rows]
r['coverage']['scope']='Union of exact startup and symbolic runtime. Abstracted box rows separately required.'
out.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:v for k,v in r['phase_analysis'].items()if k not in ('startup_rows','runtime_and_box_rows')}))
