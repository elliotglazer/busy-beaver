from pathlib import Path
import json
p=Path(__file__).resolve().parent/"receipt.json";r=json.loads(p.read_bytes())
r["stable16_counting_joint"]={"report":"COUNTING-JOINT.md","stability":"STABLE16.md","source_leaves":6337,"source_dag":327,"reachable_states":353,"source":"pa-counting-joint-shared.sites.json","table":"pa-counting-joint-shared-reuse-trimmed.tm","token_math_and_phases":json.loads((p.parent/"counting-joint-check.json").read_bytes()),"blank":json.loads((p.parent/"counting-joint-shared-blank.json").read_bytes()),"cost_details":"counting-costs.json","status":"bounded literal transfer with conventional source-level proof; no unbounded physical certificate; target remains open"}
p.write_text(json.dumps(r,indent=2)+"\n")
