from pathlib import Path
import hashlib,json,datetime
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');now=datetime.datetime.now(datetime.timezone.utc).isoformat()
def pin(p,h=None):
 q=R/p; a=hashlib.sha256(q.read_bytes()).hexdigest()
 if h: assert h==a,(p,a,h)
 return {'path':p,'sha256':a}
report=json.loads((R/'lanes/pra-lean/herbrand-cut-free-route-result.json').read_text())
for s in report['source_pins']:assert hashlib.sha256(Path(s['path']).read_bytes()).hexdigest()==s['sha256']
out={'utc':now,'reviewer':'root','status':'PASS_CONVENTIONAL_CONSTRUCTION_RELATIVE_TO_PINNED_HAUPTSATZ','source':pin('lanes/pra-lean/herbrand-cut-free-route.txt','4ad18fd44eb22d798ca3a8b965d7ef347a0c3d3449e395de5b6d49fd7f0e6ebb'),'checked':['Exact LK constructor cases match the inspected pinned source.','Hilbert allSpec, allDist, MP and GEN translations preserve closed side premises and explicit freshness.','Backward E-only closure rules out all and cut; no unproved general subformula theorem is used.','Expansion merge preserves each input reading, including conjunction cross-branches.','The and-rule merges both side-context witness lists; contraction also uses merge.','Grounding uses valuation pullback and allows atom collisions.','Root-prefix paths retain original matrix indices and term tuple provenance.'],'remaining':['Compile and audit the exact imported cut-elimination theorem.','Implement and check the typed expansion recursion and Hilbert adapters.','Compose with the separately required PRA Boolean/equational compiler.'],'kernel_proof_claim':False}
(R/'review/pra-herbrand-source-review.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
folmeta=json.loads((R/'lanes/k214-lean/Semantic/Fol-port.json').read_text())
source=(R/'lanes/champion-lean-build/semantic-reference'/folmeta['source']).read_text(encoding='utf-8').splitlines(keepends=True)
omit={i for a,b in folmeta['omitted_source_ranges'] for i in range(a,b+1)}
kept=[]
for i,line in enumerate(source,1):
 if i in omit:continue
 if i in (120,360):line=line.replace('/--','/-',1)
 kept.append(line)
expected=folmeta['added_wrapper']+''.join(kept)
actual=(R/folmeta['port_path']).read_text(encoding='utf-8')
assert expected==actual,'Port contains a change beyond approved wrapper/omissions/docs'
(R/'review/k214-first-fol-port-review.json').write_text(json.dumps({'utc':now,'status':'EXACT_SOURCE_DIFF_PASS','port':pin(folmeta['port_path'],folmeta['port_sha256']),'retained_proof_bodies_unchanged':True,'local_open_form_preserved':'open Form\n' in actual,'observed_aws_compile':'PASS in command f54a729e-b6a1-475d-900c-5e2b93bc7e35','axiom_audit':'pending independent audit module'},indent=2)+'\n',encoding='utf-8')
status=json.loads((R/'review/research-status.txt').read_text())
status['updated_utc']=now;status['previous_goal_turn']='progress: restored browser control, completed five Lean checks, compiled first Fol port and repaired EFA keyword syntax; source reviews added'
status['champion_lean']['phase']='First five proof-leaf checks passed. First semantic Fol port compiled. EFA erasure syntax repair and imported PRA Hauptsatz audit submitted.'
status['champion_lean']['browser_status']='Restored by app reload and a fresh CloudShell tab in the same signed-in Chrome profile.'
status['champion_lean']['successful_proof_batch']=pin('lanes/champion-lean-build/first-lemmas2-results.json')
status['champion_lean']['new_sealed_endpoints']=0
status['champion_lean']['axioms']={'K214.Runtime.blank_halts_iff_native':['propext','Quot.sound'],'EFA303.Proof.pairEta':[],'PRA243.Proof.rightIdentity':[]}
(R/'review/research-status.txt').write_text(json.dumps(status,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'herbrand_source_review':'PASS_RELATIVE_TO_PINNED_HAUPTSATZ','fol_source_diff':'PASS','frozen_endpoints_sealed':0}))
