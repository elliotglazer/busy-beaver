import hashlib,json
from pathlib import Path
out=Path(__file__).resolve().parent
paths=["FIXED-ARGUMENT.md","TESTER-FOLD.md","nf192.sites.json","nf192.rerendered.tm","count-donor/drop3.sites.json","count-donor/drop3-reuse-trimmed.tm","count-donor/drop3-reuse-trimmed.tm.frames.json","count-donor/drop3-blank.json","register-support/PROOF.md","register-support/bounded-prices.json","count-donor/disjoint-21111221.json","count-donor/macro-invariant.json"]
sha=lambda p:hashlib.sha256((out/p).read_bytes()).hexdigest()
obj={"best_checked_count":189,"NF187_achieved":False,"ordinary_Q190_achieved":False,"drop3":{"source_leaves":3173,"table_states":189,"table_transitions":378,"full_frames":76152,"literal_steps":50558573,"first_AX_step":16817,"safe_pc":118,"safe_step":57607,"safe_gap":55,"extended_source_returns":300,"extended_blank_step":212923},"dead_source_pcs":[570,571,2629,2630],"register_abstract_frames":619072,"dead_pc_variant_count":16,"sha256":{p:sha(p) for p in paths}}
(out/"receipt.json").write_text(json.dumps(obj,indent=2)+"\n")
