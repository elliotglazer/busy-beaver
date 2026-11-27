from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

root=Path(__file__).resolve().parents[1]
p=root/"review/astra62-progress-review.json"
out=json.loads(p.read_text(encoding="utf-8"))
out["snapshot_utc"]=datetime.now(timezone.utc).isoformat()
out["previous_goal_turn_classification"]="no progress: answered the user's notes question; no research artifact changed"
out["this_goal_turn_classification"]="progress: independently reviewed outgoing/incoming ZF obstructions, positive two-star translation, Q formula-bank bridge, and PA selected-gate equivalence; tested exact gate and modal/ordinary-proof supplements"
out["targets"]["PA"]["states_at_most"]=184
out["targets"]["Q"]["states_at_most"]=183
out["q_review"]["HFS_scope"]="Specific history coding, irrespective of state count; the Q183 goal is not frozen to that convention."
out["q_review"]["skeleton_update"]={
 "status":"Full finite 49-clause Horn-DAG to ordinary Q proof comparison accepted on paper; no complete executable proof printer yet.",
 "root_review":"review/q-dag-proof-simulation-review.txt",
 "uncapped_verifier_bits":20420,
 "uncapped_blank_driver_bits":25573,
 "independent_oracle_cases":262,
 "limits":"Polynomial-time unary phase coverage in full B and a <=183-state literal table remain open."
}
out["pa_review"]["counting_joint_update"]={
 "report":"pa/astra62/COUNTING-JOINT.md",
 "source_instructions":6337,
 "literal_reachable_states":353,
 "finite_decoder_cases":15601,
 "status":"Measured experimental table only; unbounded physical certificate open; PA196 remains the qualified baseline."
}
out["zf_review"]["outgoing_star"]={
 "status":"Independent paper review accepts ZF-provable consistency of the H2(0,d)-only restriction; hence it cannot supply the goal under Con(ZF).",
 "review":"review/zf-outgoing-star-independent-review.txt",
 "finite_gate_cases":2640,
 "finite_H3_H4_cases":3240,
 "finite_restricted_H2_cases":180
}
out["zf_review"]["bidirectional_star"]={
 "status":"Independent paper review accepts ZF-internal refutation equivalence; root extends it to every fixed anchor numeral.",
 "review":"review/zf-bidirectional-star-independent-review.txt",
 "smallest_tested_exact_star_raw_count":228,
 "smallest_tested_superset_raw_count":218,
 "literal_target_achieved":False
}
out["zf_review"]["incoming_zero"]={
 "status":"Independent paper review accepts a ZF-definable sorted graph model, hence ZF-provable consistency, even with all diagonal witnesses.",
 "review":"review/zf-incoming-zero-independent-review.txt"
}
out["zf_review"]["full_H2_duplication"]={
 "source_instructions_before":4341,"source_instructions_after_both":4231,
 "best_measured_count":217,"primitive_failures":3,"primitive_cases":5574,
 "status":"Source optimization only; table rejected; qualified baseline207 unchanged."
}
out["pa_review"]["current_implementation_focus"]="Direct modifications of qualified PA196; unary-environment353 is an earlier alternative calculus."
out["pa_review"]["selected_vacuity"]={
 "root_review":"review/pa-selected-vacuity-independent-review.txt",
 "status":"Abstract same-deductive-closure comparison accepted on paper; selected literal table rejected at PC2204.",
 "source_instructions_before":3812,"source_instructions_after":3501,
 "measured_states":223,"qualified":False,
 "unmodified_calculus_dup_states":213,"unmodified_calculus_dup_primitive_cases":4889
}
out["q_review"]["formula_banks"]={
 "status":"Local capture-safe substitution and chart theorem accepted on paper; full B phase coverage remains open.",
 "root_review":"review/q-bank-phase-independent-review.txt",
 "ordinary_quantified_bridges_replayed":5,"capture_rejections":2,
 "conditional_single_tape_phase_exponent":24,"literal_target_achieved":False
}
new=[
 "review/q-dag-proof-simulation-review.txt",
 "review/q-dag-ui-independent.json",
 "q/astra62/UNCAPPED.md",
 "q/astra62/uncapped-receipt.json",
 "pa/astra62/COUNTING-JOINT.md",
 "review/zf-outgoing-star-independent-review.txt",
 "review/zf-outgoing-star-independent.json",
 "review/check_zf_outgoing_star.py",
 "zf/astra62/OUTGOING-STAR-OBSTRUCTION.md",
 "review/zf-bidirectional-star-independent-review.txt",
 "review/zf-bidirectional-star-independent.json",
 "review/check_zf_bidirectional_star.py",
 "zf/astra62/BIDIRECTIONAL-STAR.md",
 "review/zf-incoming-zero-independent-review.txt",
 "zf/astra62/INCOMING-ZERO-OBSTRUCTION.md",
 "review/q-bank-phase-independent-review.txt",
 "review/q-bank-independent.json",
 "review/check_q_bank_bridges.py",
 "q/astra62/BANK-PHASE.md",
 "q/astra62/bank_search.py",
 "review/pa-selected-vacuity-independent-review.txt",
 "pa/astra62/PA184-SELECTED-VACUITY.md",
 "pa/astra62/PA184-RECEIPT.json",
]
old={r["path"]:r for r in out["files"]}
out["prior_file_pins_before_update"]=list(old.values())
for relative in new:
 data=(root/relative).read_bytes()
 old[relative]={"path":relative,"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
out["files"]=[old[k] for k in sorted(old)]
p.write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"targets":out["targets"],"literal_targets_achieved":out["literal_targets_achieved"],
 "pinned_files":len(out["files"]),"status":out["goal_status"]}))

