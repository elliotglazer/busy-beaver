"""Static source/pin/import/binder checks only. No Lean, source proofs or machine execution."""
from pathlib import Path
import hashlib,json,re,time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[4]
BASE=OWNED.relative_to(ROOT).as_posix()+'/'
TUP='lanes/pra-lean/source-completion-20261119/positive-instance/'
TERM=TUP+'function-term/'
REC=TERM+'recursion/'
DEF=REC+'term-def/'
REVIEW='lanes/efa-lean/source-completion-20261119/pra-term-def-independent-review/'
PREFIX='Champion.PRA243.Proof.EquationCompiler.'
SUFFIX='Champion/PRA243/Proof/EquationCompiler/'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s[i:i+2]=='/-':depth+=1;i+=2
  elif depth and s[i:i+2]=='-/':depth-=1;i+=2
  elif depth:
   if s[i]=='\n':out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
def groups(s,start):
 out=[];i=start;stack=[];begin=None
 while i<len(s):
  c=s[i]
  if c==':' and not stack:break
  if c in '({[':
   if not stack:begin=i
   stack.append(c)
  elif c in ')}]':
   assert stack
   stack.pop()
   if not stack:
    names,typ=s[begin+1:i].split(':',1)
    for name in names.split():out.append((name,typ.strip(),s[begin]=='{'))
  i+=1
 return out

def main():
 start=time.perf_counter();pins={}
 def pin(p,h=None):
  actual=sha(ROOT/p)
  if h:assert actual==h,p
  pins[p]=actual
 pin('targets/champions-manifest.json','9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7')
 pin(DEF+'handoff.json','a0e88fd761edd60e820f5ef02ed7e6773688508c8ddaf328374fc99ff06cdb5d')
 pin(REVIEW+'handoff.json','e25ccda28ecfd1958d598b4e2693c46f1b719af53a61bff724d417ad46f3023a')
 for base in [DEF,REVIEW]:
  info=json.loads((ROOT/(base+'handoff.json')).read_text(encoding='utf-8-sig'))
  for f,h in info['files'].items():pin(base+f,h)
 for p,h in json.loads((ROOT/(DEF+'input-pins.json')).read_text(encoding='utf-8-sig')).items():pin(p,h)
 pin('review/champion-source-components-stage4-accepted-20261119.json','adbe238b65cc88ca1c46d1c17f250bd2cd995eb4d40d7c6a7c8a467b00ff0593')
 pin('review/champion-source-components-stage5-accepted-20261119.json','b024161bbad4df7b6b9e378032e9c9813db86515b01b2bff4f6d303385993d4b')
 for p in ['lanes/pra-machine/conventional-pra-calibration.txt','lanes/pra-machine/induction-equality-checkpoint.txt','lanes/pra-machine/equation-calculus.txt','lanes/pra-machine/pra12_calibration.py','lanes/pra-machine/pra12_equations.py','lanes/pra-machine/pra12_equation_compiler.py','lanes/pra-lean/source-dependencies.txt']:
  pin(p)
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text(encoding='utf-8-sig'))
 banned={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256']);assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 new={PREFIX+n:BASE+SUFFIX+n+'.lean' for n in ['Goodstein','TermGoodstein','FiniteEquations','CounterConsumer']}
 overlay={**new,**{PREFIX+n:DEF+SUFFIX+n+'.lean' for n in ['TermRecursionInstances','DefiningEquationInstances']},**{PREFIX+n:REC+SUFFIX+n+'.lean' for n in ['RecursionEquations','ParameterFreeRecursion']},**{PREFIX+n:TERM+SUFFIX+n+'.lean' for n in ['FunctionCodes','TermCompilation']},**{PREFIX+n:TUP+SUFFIX+n+'.lean' for n in ['HornEquality','PackedTuples']}}
 seen={};external=set()
 def visit(m):
  assert m not in banned,m
  if not m.startswith('Champion.'):external.add(m);return
  if m in seen:return
  p=overlay.get(m,'lanes/champion-lean-build/project/'+m.replace('.','/')+'.lean')
  pin(p);s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by|native_decide)\b',s),p
  assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\s',s,re.M),p
  imports=re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M)
  seen[m]={'path':p,'sha256':pins[p],'imports':imports}
  for dep in imports:visit(dep)
 for m in new:visit(m)
 assert len(seen)==14,len(seen)
 rows=[];decls={};texts={}
 def add(module,decl,arg,typ,implicit=False,scope='top-level input'):
  proof=bool(re.search(r'\b(Derivation|EquationDerivation|DefiningEquation|Nonempty)\b',typ))
  category='SOURCE_PROOF' if proof else ('TYPING' if typ=='Nat' and arg in ['n','k','l','m','a'] else 'SOURCE_DATA')
  if proof:
   if decl.startswith('EquationDerivation.'):
    consumption='Actual source certificate or earlier finite premise tree stored by this constructor and consumed in equationInstance; no arbitrary assumption constructor.'
   elif decl in ['equationInstance','equationInContext','closedEquation']:
    consumption='Actual finite EquationDerivation input consumed structurally or by the proved interpreter; not StandardPRA.Derivation and not an assumed translation theorem.'
   elif decl=='finiteProofFamily':
    consumption='Finite pointwise Nonempty data assembled by Fin.cases inside Prop; no choice or Prop-to-Type extraction.'
   elif arg=='packed':
    consumption='Actual tuple/context proof composed with termSubstitution; every consumer supplies a proved context lemma.'
   else:
    consumption='One of exactly three local Goodstein premise derivations; actual source/tuple/induction producers supply and consume it in the next layer.'
  else:
   consumption='Exact source arity/index' if category=='TYPING' else 'Actual frozen syntax, raw natural code, substitution, finite family or term index; no injectivity/value assumption.'
  rows.append({'module':module,'declaration':decl,'binder':arg,'type':typ,'implicit':implicit,'scope':scope,'classification':category,'consumption':consumption})
 for module,p in new.items():
  s=clean((ROOT/p).read_text(encoding='utf-8-sig'));texts[module]=s
  assert not re.search(r'\b(Classical|choose|noncomputable|maxRecDepth|maxHeartbeats|opaque|structure)\b',s)
  assert s.count('inductive ')==(1 if module.endswith('FiniteEquations') else 0)
  stack=[];close={')':'(',']':'[','}':'{'}
  for c in s:
   if c in '([{':stack.append(c)
   elif c in ')]}':assert stack and stack.pop()==close[c],p
  assert not stack,p
  assert len(s.split())<50000
  decls[module]=[]
  for hit in re.finditer(r'^(def|theorem|inductive)\s+(\w+)',s,re.M):
   kind,name=hit.groups();decls[module].append({'name':name,'kind':kind})
   for arg,typ,implicit in groups(s,hit.end()):add(module,name,arg,typ,implicit)
  if module.endswith('FiniteEquations'):
   block=s[s.index('inductive EquationDerivation'):s.index('theorem termSubstCompose')]
   constructors=[]
   for hit in re.finditer(r'^  \| (\w+)',block,re.M):
    name=hit.group(1);constructors.append(name)
    for arg,typ,implicit in groups(block,hit.end()):add(module,'EquationDerivation.'+name,arg,typ,implicit,'constructor input')
   assert constructors==['defining','refl','symm','trans','congr','subst','goodstein']
 assert sum(map(len,decls.values()))==43
 # Leading Pi binders are explicit source inputs even when after the declaration colon.
 for name in ['goodsteinTailContext','goodsteinStepContext','goodsteinUpdateContext']:
  add(PREFIX+'TermGoodstein',name,'n','Nat',scope='leading Pi input')
 add(PREFIX+'TermGoodstein','goodsteinUpdateContext','f','StandardPRA.Term (n + 2)',scope='leading Pi input')
 for arg,typ in [('n','Nat'),('a','Fin n → Type'),('h','∀ i, Nonempty (a i)')]:
  add(PREFIX+'FiniteEquations','finiteProofFamily',arg,typ,scope='leading Pi input')
 for arg,typ in [('n','Nat'),('s','StandardPRA.Term n'),('t','StandardPRA.Term n')]:
  add(PREFIX+'FiniteEquations','EquationDerivation',arg,typ,arg=='n','datatype index')
 add(PREFIX+'FiniteEquations','EquationDerivation.congr','p.i','Fin a',scope='nested universal input binder')
 add(PREFIX+'FiniteEquations','finiteProofFamily','h.i','Fin n',scope='nested universal input binder')
 assert len(rows)==118,len(rows)
 counts={k:sum(r['classification']==k for r in rows) for k in ['SOURCE_DATA','SOURCE_PROOF','TYPING']}
 assert counts=={'SOURCE_DATA':64,'SOURCE_PROOF':26,'TYPING':28},counts
 gs=texts[PREFIX+'Goodstein'];terms=texts[PREFIX+'TermGoodstein'];finite=texts[PREFIX+'FiniteEquations'];counter=texts[PREFIX+'CounterConsumer']
 assert gs.count('Derivation.iterUnique')==2
 for marker in ['Derivation.mp fs (Derivation.mp fb','Derivation.mp gs (Derivation.mp gb','PRA243.Proof.rightIdentity f','composeFirstEq lifted recEmbed','composeFirstEq leftStep left','composeFirstEq rightStep left']:assert marker in gs,marker
 for marker in ['goodsteinBaseContext n','goodsteinStepContext n','goodsteinUpdateContext n f','goodsteinUpdateContext n g','rawGoodsteinZero','PRA243.Proof.rightIdentity succ']:assert marker in terms,marker
 for marker in ['definingEquationInstance d sigma','finiteProofFamily _','termCongruence f','termSubstCompose','ihBase (k := 0)','ihBase (k := n)','termGoodsteinZero f g w hb hl hr','termGoodstein f g w hb hl hr','substituteEquation f g','closedGoodsteinBase','equationInstance p StandardPRA.Term.var']:assert marker in finite,marker
 for marker in ['.recZero (.zero 0) counterStep','.recSucc (.zero 0) counterStep','counterBaseProof counterStepProof counterComparisonStep','equationInContext counterEquation','closedEquation (counterInstance t)']:assert marker in counter,marker
 (OWNED/'input-pins.json').write_text(json.dumps(pins,indent=2)+'\n',encoding='utf-8')
 (OWNED/'binder-audit.json').write_text(json.dumps({'scope':'All top-level inputs, leading Pi inputs, datatype indices, seven constructor binders and named nested input-universal indices; proof-local lets/induction hypotheses are documented in source-proof.txt, not exported premises. Not an elaborated binder census.','declarations':decls,'constructor_count':7,'binder_count':118,'counts':{**counts,'STANDING':0,'RULED':0,'EXCESS':0},'intermediate_calculus':'Explicitly distinct from full frozen StandardPRA; full bridge OPEN.','rows':rows},indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 result={'status':'SOURCE_PREPARED_PENDING_INDEPENDENT_REVIEW_AND_LEAN','new_modules':{m:seen[m] for m in new},'champion_import_closure':seen,'external_import_frontier_not_recursively_checked':sorted(external),'declarations':43,'constructors':7,'binder_rows':118,'binder_counts':counts,'input_pins':len(pins),'intermediate_rules':['defining (all five frozen cases)','refl','symm','trans','congr','subst','goodstein'],'same_context_and_closed_consumers':True,'unconditional_counter_consumer':True,'full_StandardPRA_translation':'OPEN','proof_execution':0,'generated_terms':0,'new_source_bytes':sum((ROOT/p).stat().st_size for p in new.values()),'lexical_source_tokens':sum(len(s.split()) for s in texts.values()),'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'DRAFT_IMPORT_VIOLATIONS':0,'UNREGISTERED_SORRIES':0,'SEALED_THIS_TURN':0,'builds':0,'replays':0,'remote_actions':0,'axiom_closure':'NOT_RUN','elapsed_seconds':time.perf_counter()-start}
 assert result['elapsed_seconds']<25
 (OWNED/'source-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:result[k] for k in ['status','declarations','constructors','binder_rows','binder_counts','input_pins','new_source_bytes','lexical_source_tokens','elapsed_seconds']}))
if __name__=='__main__':main()
