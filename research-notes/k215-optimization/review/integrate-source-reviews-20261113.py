from pathlib import Path
import datetime, hashlib, json
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def pin(p,h):
 q=R/p
 assert sha(q)==h, (p,sha(q),h)
 return {'path':p,'sha256':h}
def write(p,d):
 q=R/p
 q.write_text(json.dumps(d,indent=2)+'\n',encoding='utf-8')
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
source=pin('lanes/efa-lean/contamination-erasure-source-proof.txt','0a9bd5a6a6ba879f080554ff8ff68cd197d88fbf50b05520d5995ffce658cf81')
meaning=pin('lanes/champion-lean-build/project/Champion/EFA303/Meaning.lean','7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe')
pair=lambda a,b:(a+b)*(a+b+1)//2+b
assert 4*pair(1,0)==4 and 4*pair(0,4)+3==59 and 4*pair(59,1)==7324
write('review/efa-contamination-erasure-review.json',{
 'utc':now,'reviewer':'root','status':'PASS_CONVENTIONAL_SOURCE_PROOF','source':source,'frozen_meaning':meaning,
 'checked':['All nineteen frozen axiom formulas are equality-ended Horn spines for arbitrary raw parameters.','Modulo-four distinctions and Cantor injectivity exhaust MP majors, including the sole zero implication alias.','The dependent five-class proof induction carries actual Bare proofs; the target case carries Bare(59).','Forward extraction preserves axiom instances and MP predecessors; reverse inclusion adds the existing bridge and one MP.','Term-code aliases do not change equality formula residues.'],
 'conclusions':['Nonempty(Full(1)) iff Nonempty(Bare(59)).','For every raw a,b, Nonempty(Full(E(a,b))) iff Nonempty(Bare(E(a,b))).'],
 'limits':['No Lean compilation or axiom audit established by this review.','Runtime simulation, fair search and Bare-to-EFA comparison remain separate.']})
p=R/'lanes/champion-lean-build/semantic-reuse-plan.json'
old=p.read_bytes(); oldsha=hashlib.sha256(old).hexdigest()
assert oldsha=='ad96a06f06ed6abaf3d2e80ea7043b1bc8673cceb80302b132000ae94abccb84'
review=pin('lanes/k214-lean/semantic-reuse-review.json','9cbc11fe48ac93a846b9f34b12b2f96e607347260aac62308e83422643021ac5')
backup=R/'review/semantic-reuse-plan-before-context-fix.json'
if backup.exists(): assert backup.read_bytes()==old
else: backup.write_bytes(old)
plan=json.loads(old)
for s in plan['checked_spans']:
 s['omit_declaration_ranges']=[[s['first_line'],s['last_line']]]
 if s['source'].endswith('/Fol.lean') and s['first_line']==89:
  s['omit_declaration_ranges']=[[89,98],[102,102]]
  s['retain_local_commands']=[{'line':100,'text':'open Form'}]
  fol=(R/'lanes/champion-lean-build/semantic-reference'/s['source']).read_text().splitlines()
  assert fol[99].strip()=='open Form'
plan['context_fix_utc']=now
plan['independent_context_review']=review
plan['previous_plan_sha256']=oldsha
plan['proposed_reuse']='Keep frozen Meaning as sole definition owner. A project-owned modular port may omit only omit_declaration_ranges, preserving local commands, namespaces, section parameters and retained proof bodies. Convert detached declaration doc comments to ordinary comments. The original reference tree stays read-only. Do not import unchanged duplicate-definition modules alongside Meaning.'
write(str(p.relative_to(R)),plan)
write('lanes/champion-lean-build/first-lemmas-handle.json',{'utc':now,'command_id':'10c32f25-5d7d-43f6-9bd2-230881c765d3','instance':'i-0d554310f02f6be10','region':'us-west-2','submission_observed':True,'results_pending':True,'payload_sha256':sha(R/'lanes/champion-lean-build/first-lemmas-ssm.json')})
print(json.dumps({'efa_review':'PASS_CONVENTIONAL_SOURCE_PROOF','reuse_plan_sha256':sha(p),'cloud_command':'10c32f25-5d7d-43f6-9bd2-230881c765d3'}))
