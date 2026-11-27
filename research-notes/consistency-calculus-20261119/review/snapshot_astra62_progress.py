"""Refresh pins and current targets while preserving accumulated audit findings."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
paths = [
    'review/pa-ground-substitution-review.md',
    'review/pa-descent-reverse-reading.md',
    'review/pa-predecessor-counterexample-review.md',
    'review/pa-ground-abstraction-independent.json',
    'review/sk-fixed-symbol-exploit-independent.json',
    'review/q-normalization-review.md',
    'review/q-support-pruning-independent.json',
    'review/q-finite-depth-independent-review.md',
    'review/q-hfs-obstruction-independent-review.md',
    'review/pa-single-descent-row.md',
    'pa/astra62/descent_check.py', 'pa/astra62/TRANSLATIONS.md',
    'pa/astra62/descent-price.json', 'pa/astra62/descent-layout.json',
    'q/astra62/PROJECTION.md', 'q/astra62/PALETTE.md',
    'q/astra62/PRUNING.md', 'q/astra62/SPINES.md',
    'q/astra62/FINITE-DEPTH.md', 'q/astra62/UNRESTRICTED.md',
    'q/astra62/HFS-OBSTRUCTION.md', 'q/astra62/HORN.md',
    'q/astra62/REPORT.md', 'q/astra62/receipt.json',
    'pa/astra62/merged-descent.json', 'pa/astra62/horn-source.json',
    'zf/astra62/IMPLICIT-206.md',
    'zf/astra62/REPORT.md', 'zf/astra62/receipt.json',
]
out = {
    'snapshot_utc': datetime.now(timezone.utc).isoformat(),
    'previous_goal_turn_classification': 'progress',
    'this_goal_turn_classification': 'progress',
    'goal_status': 'active',
    'targets': {'ZF': {'states_at_most': 206, 'metatheory': 'ZF'},
                'PA': {'states_at_most': 184, 'metatheory': 'PA'},
                'Q': {'states_at_most': 183, 'metatheory': 'I-Delta0+Omega1'}},
    'literal_targets_achieved': {'ZF': False, 'PA': False, 'Q': False},
    'retained_qualified_counts': {'ZF': 207, 'PA': 196, 'Q_full_B': None},
    'pa_review': {
        'old_SK_checker': 'actual fixed-symbol substitution exploit independently reproduced; not the PA196 baseline',
        'descent_calculus': 'two predecessor-counterexample rows replace quantification/induction rows; equality reflexivity derived',
        'internal_comparison': 'independent paper review accepts abstract repaired calculus refutability iff ordinary PA refutability in PA',
        'type_erasure': 'unique normalized first-order reading with fixed signatures; nested d eliminated by total unique graphs',
        'forward_coherence': 'closed assignments give exact bracket-substitution identity; contextual SK rules suffice',
        'bounded_supplement': '9744 substitution cases pass; nonfresh variant has explicit counterexample',
        'emitter_only': {'before_dag_nodes': 238, 'descent_balanced_nodes': 200,
                         'worker_optimized_nodes': 167, 'instructions': 4586},
        'limits': 'no complete executable ordinary-proof compiler or literal target machine; emitter cost excludes proof driver and runtime',
        'single_row_reduction': 'R(P,x)=P0->((P(dP)->P(S(dP)))->Px replaces both descent rows; independently checked in both directions',
        'single_row_full_horn_source_nodes': 417,
    },
    'q_review': {
        'accepted_lemmas': ['local annotation projection', 'palette saturation under stated structural-width bound', 'support pruning of ordinary shared proofs'],
        'independent_checks': {'prefixes': 40, 'input_rows': 6120, 'retained_rows': 618},
        'negative_family': '2^d distinct tagged spines survive these normalizers on O(d^2)-bit theorem proofs; no polynomial dictionary covers all such outputs',
        'finite_depth_obstruction': 'independent paper review accepts: consistent standard S2/B cannot prove existential polynomial-row, polylog-logical-depth replacement; hence NW is unavailable',
        'exact_HFS_obstruction': 'independent paper review accepts: no standard-nonhalting machine has B-provable ordinary-Q-inconsistency-to-halting implication with the archived chronological square-pair HFS vectors',
        'HFS_scope': 'specific history coding, irrespective of state count; the current Q183 goal is not frozen to this archived convention',
        'limits': 'all-machine impossibility for conventional flat histories is not established; deep generated proofs, unrestricted synthesis, and full-B literal machine remain open',
    },
    'zf_review': {
        'worker_variants': 'protected split-return207/208 have measured tables; additional206 attempt fails ordinary blank start',
        'limits': 'no newly accepted <=206 literal construction; warm proof-word protocol repaired but cold initialization remains invalid',
    },
    'files': [],
}
snapshot = ROOT / 'review/astra62-progress-review.json'
if snapshot.exists():
    previous = json.loads(snapshot.read_text(encoding='utf-8'))
    targets = out['targets']
    previous['snapshot_utc'] = out['snapshot_utc']
    previous['targets'] = targets
    previous['goal_status'] = 'active'
    previous['literal_targets_achieved'] = out['literal_targets_achieved']
    previous['retained_qualified_counts'] = out['retained_qualified_counts']
    previous['prior_file_pins_before_update'] = previous.get('files', [])
    paths = sorted(set(paths) | {p['path'] for p in previous.get('files', [])})
    previous['files'] = []
    out = previous
for relative in paths:
    data = (ROOT / relative).read_bytes()
    out['files'].append({'path': relative, 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)})
snapshot.write_text(json.dumps(out, indent=2) + '\n', encoding='utf-8')
print(json.dumps({'snapshot_utc': out['snapshot_utc'], 'files_pinned': len(paths),
                  'targets_achieved': False, 'goal_status': 'active'}))
