"""Independent static pin/import/binder review. Never runs Lean or producer code."""
from pathlib import Path
import hashlib,json,re,time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[3]
BASE='lanes/efa-lean/source-completion-20261119/formula-syntax/formula-equivalence/substitution/'
SYNTAX='lanes/efa-lean/source-completion-20261119/formula-syntax/'
PREFIX='Champion.EFA303.Proof.'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s[i:i+2]=='/-': depth+=1;i+=2
  elif depth and s[i:i+2]=='-/': depth-=1;i+=2
  elif depth:
   if s[i]=='\n':out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
def main():
 start=time.perf_counter();pins={}
 def pin(p,h=None):
  actual=sha(ROOT/p)
  if h:assert actual==h,p
  pins[p]=actual
 pin(BASE+'handoff.json','b21eff55cea26b73a104ba900a8dd71001149bf5b63623abf8b89ea5a581069f')
 info=json.loads((ROOT/(BASE+'handoff.json')).read_text(encoding='utf-8-sig'))
 for f,h in info['files'].items():pin(BASE+f,h)
 for p,h in json.loads((ROOT/(BASE+'input-pins.json')).read_text(encoding='utf-8-sig')).items():pin(p,h)
 pin('review/champion-source-components-stage4-accepted-20261119.json','adbe238b65cc88ca1c46d1c17f250bd2cd995eb4d40d7c6a7c8a467b00ff0593')
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text(encoding='utf-8-sig'))
 banned={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256']);assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 new={PREFIX+Path(f).stem:BASE+f for f in info['files'] if f.endswith('.lean')}
 overlay={**new,**{PREFIX+n:SYNTAX+n+'.lean' for n in ['FoundationFormulas','FoundationFormulaSupport','FoundationFormulaOperations','FoundationFormulaCapture']},**{PREFIX+n:SYNTAX+'formula-equivalence/'+n+'.lean' for n in ['FoundationFormulaNegation','FoundationFormulaImplication']},PREFIX+'FoundationTermSubstitution':'lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean',PREFIX+'FoundationTermRenaming':'lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationTermRenaming.lean',PREFIX+'FoundationBoundTermSubstitution':'lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationBoundTermSubstitution.lean'}
 seen={};external=set()
 def visit(m):
  assert m not in banned,m
  if not m.startswith('Champion.'):external.add(m);return
  if m in seen:return
  p=overlay.get(m,'lanes/champion-lean-build/project/'+m.replace('.','/')+'.lean')
  pin(p);s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by|native_decide)\b',s),p
  assert not re.search(r'^\s*(?:private\s+|public\s+)?axiom\s',s,re.M),p
  imports=re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M)
  seen[m]={'path':p,'sha256':pins[p],'imports':imports}
  for dep in imports:visit(dep)
 for m in new:visit(m)
 assert len(seen)==24,len(seen)
 audit=json.loads((ROOT/(BASE+'binder-audit.json')).read_text(encoding='utf-8-sig'))
 rows=audit['rows'];assert len(rows)==140
 decls={}
 for m,p in new.items():
  s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(structure|inductive|opaque|set_option|Classical|choose)\b',s),p
  decls[m.rsplit('.',1)[1]]=re.findall(r'^\s*(?:def|theorem)\s+(\w+)',s,re.M)
 assert sum(map(len,decls.values()))==21
 assert {(r['module'],r['declaration']) for r in rows}=={(m,d) for m,ds in decls.items() for d in ds}
 assert sum(r['bin']=='SOURCE' for r in rows)==130
 assert sum(r['bin']=='TYPING' for r in rows)==10
 proof_names={'bound','p','leftSuccess','rightSuccess','success','different','fresh','minor','major'}
 reasons={
 'bound':'Membership premise of the output freshness implication; normalize.fresh is applied to this actual membership.',
 'p':'Ordinary finite implication input; consumed through actual alpha transport, GEN, INST and MP. Later consumers supply identity or previously produced comparison.',
 'leftSuccess':'Ordinary local partial-substitution success; combined into implication success and supplied to frozen INST; later calls supply computed result.property.',
 'rightSuccess':'Ordinary local partial-substitution success; combined into implication success and supplied to frozen INST; later calls supply computed result.property.',
 'success':'Ordinary body substitution success; absent-target branch identifies result with input by uniqueness; occurring-target branch recurses with this equality. Downstream caller supplies computed result.property.',
 'different':'Uniform retained-binder admissibility: makes the actual label==x test false when target occurs. Stronger than needed for absent targets but source-correct for the displayed local rule.',
 'fresh':'Uniform retained-binder admissibility: rules out the actual capture test. Common-body versions use exact readTerm_bShift; no Foundation renderer-fidelity conclusion.',
 'minor':'Ordinary finite prepared-formula proof, consumed by outer frozen minor-first MP.',
 'major':'Ordinary finite prepared-implication proof, consumed by inner MP with the actually computed implication comparison.'}
 for r in rows:
  r['independent_verdict']='ACCEPT_SOURCE_ONLY_PENDING_ELABORATION'
  r['independent_bin']=r['bin']
  r['independent_reason']=reasons.get(r['binder'],'Context arity needed to form exact Fin/Semiformula/Semiterm types.' if r['bin']=='TYPING' else 'Explicit arbitrary source syntax, name data or finite reservation; inspected against the actual declaration and body.')
 proof_count=sum(r['binder'] in proof_names for r in rows)
 assert proof_count==18,proof_count
 binder={'status':'SOURCE_BINDER_REVIEW_COMPLETE_PENDING_LEAN','scope':'Every explicit/implicit top-level input and leading quantified binder in the pinned three sources; not a compiled binder census. All 140 source rows manually compared with declarations and consumers.','counts':{'SOURCE':130,'TYPING':10,'STANDING':0,'RULED':0,'EXCESS':0},'logical_inputs':18,'source_data_inputs':112,'main_unconditional_comparisons_proof_inputs':0,'rows':rows}
 (OWNED/'binder-review.json').write_text(json.dumps(binder,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 new_bytes=sum((ROOT/p).stat().st_size for p in new.values())
 result={'status':'SOURCE_REVIEW_PASS_PENDING_LEAN','pins':pins,'new_modules':{m:seen[m] for m in new},'champion_import_closure':seen,'external_import_frontier_not_recursively_certified':sorted(external),'declarations':decls,'binder_rows':140,'logical_input_binders':18,'new_source_bytes':new_bytes,'generated_terms':0,'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'textual_holes_custom_axioms_or_draft_imports':0,'full_foundation_rewrite_readback':'OPEN','faithful_renderer_choice':'OPEN','kernel_axiom_check':'NOT_RUN','builds':0,'source_proof_or_machine_execution':0,'producer_checkers_executed':0,'replays':0,'remote_actions':0,'SEALED_THIS_TURN':0,'elapsed_seconds':time.perf_counter()-start}
 (OWNED/'independent-check.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 print(json.dumps({'status':result['status'],'pins':len(pins),'closure':len(seen),'binders':140,'logical_inputs':18,'bytes':new_bytes,'static_seconds':result['elapsed_seconds']}))
if __name__=='__main__':main()
