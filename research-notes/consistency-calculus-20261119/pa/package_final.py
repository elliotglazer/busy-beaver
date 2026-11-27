"""Refresh this research lane's local receipt without touching references."""
from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
previous=HERE/'receipt.json'
archive=HERE/'receipt-first-packet.json'
if not archive.exists():archive.write_bytes(previous.read_bytes())
names=['REPORT.md','CONTINUATION.md','INTERNAL-REVERSE.md','contextual_fold.py','contextual_reroute.py','contextual-collection.json','contextual-search.json','contextual-reroute.json','continuation-receipt.json','receipt-first-packet.json','dp-gate-startup-fresh32/candidate.native.tm','dp-gate-startup-fresh32/candidate205.tm','dp-gate-startup-fresh32/runtime.json','dp-gate-startup-fresh32/dense-binding.json']
result={
 'status':'PA191_OPEN_NO_SMALLER_ACCEPTED_MACHINE',
 'target_states':191,
 'smallest_retained_literal_states':196,
 'new_checked_layout_states':205,
 'baseline_internal_equivalence':'ORDINARY_CON_PA_BICONDITIONAL_ACCEPTED_AT_CONVENTIONAL_PAPER_PROOF_LEVEL_RELATIVE_TO_PINNED_COMPILER_CONTRACTS',
 'root_review':'../review/pa196-internal-review.txt',
 'new_kernel_verification':False,
 'new_coded_translator_implementation':False,
 'complete_symbolic_primitive_cases':4959,
 'complete_context_interior_entries':7620,
 'complete_context_unique_frames':9601,
 'contextual_pair_fold_trials':103140,
 'contextual_single_edge_trials':63180,
 'contextual_successes':[],
 'predicate_induction_emitter':{'primitive_instructions':572,'dag_nodes':79,'complete_calculus':False,'literal_machine':False},
 'hashes':{name:sha(HERE/name) for name in names},
}
previous.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'receipt_sha256':sha(previous),'status':result['status']}))
