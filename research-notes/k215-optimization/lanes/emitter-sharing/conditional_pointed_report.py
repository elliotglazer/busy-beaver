from pathlib import Path
import json,datetime
HERE=Path(__file__).resolve().parent
point=json.loads((HERE/'conditional-pointed-search'/'result.json').read_text())
local=json.loads((HERE/'local-seed-search'/'result.json').read_text())
summary={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'pointed_pair_evaluations':sum(x['evaluated']for x in point['results']),'local_pair_evaluations':sum(x['evaluated']for x in local['results']),'pointed_best_dag':198,'local_best_dag':198,'pointed_checked_physical_upper_bound':217,'local_checked_physical_upper_bound':217,'pointed_runtime_cases':5522,'local_runtime_cases':5601,'both_startup_steps':58142,'scope':'Bounded source-sharing optimization and Python replay of literal tables. Accepted 214-state source and table unchanged. Mathematical equivalence/no-G comparison is a separate open task; no Lean theorem claim.'}
(HERE/'conditional-pointed-search'/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
with (HERE.parent.parent/'research'/'emitter-sharing.txt').open('a',encoding='utf-8')as f:
 f.write('\n\n'+summary['utc']+' Conditional-pointed and LocalSeed source-sharing pass\n')
 f.write('Conditional-pointed changes only the initial request, reducing4363 to4247 primitives. All eight direct/commuted and narrow/whole-source variants tested with two closed rotations (temporary DAG +1 allowed), exact primitive word and two CFG checks, depth<=38, zero-run<=6 and the CI1 six-zero-tail guard. '+str(summary['pointed_pair_evaluations'])+' pairs tested. Direct whole-core199->198 DAG; other forms remained199. Three smaller token splices preserving the original closure cost201 DAG.\n')
 f.write('LocalSeed removes only the outer quantifier of the initial request,4363->4308 primitives. Four layouts tested, '+str(summary['local_pair_evaluations'])+' pairs; whole-core remains198 DAG and direct-drop199. Both best198-DAG sources physically allocate217 states. Pointed5522/5522 and LocalSeed5601/5601 runtime cases passed; both exact startup58142 steps and native box rows match. Sources, allocations and receipts under conditional-pointed-search/, conditional-pointed-allocation/, local-seed-search/, local-seed-allocation/. This is a negative optimization result relative to accepted214, not a complete semantic theorem.\n')
print(json.dumps(summary,indent=2))
