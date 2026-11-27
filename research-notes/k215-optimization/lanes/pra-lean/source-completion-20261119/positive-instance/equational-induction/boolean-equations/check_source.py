"""Read-only static source diagnostics, plus reports in this owned directory.
Never imports or executes a Lean source, generator, proof, machine or remote tool.
"""
from pathlib import Path
import hashlib,json,re,time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[5]
PARENT=OWNED.parent
BASE=OWNED.relative_to(ROOT).as_posix()+'/'
PREFIX='Champion.PRA243.Proof.EquationCompiler.BooleanEquations.'
SUFFIX='Champion/PRA243/Proof/EquationCompiler/BooleanEquations/'
STATUS='SOURCE_PREPARED_PENDING_DEPENDENCY_REVIEW_AND_LEAN'

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):return path.read_text(encoding='utf-8-sig')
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
 assert depth==0,'unclosed comment'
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

def reject_forbidden(s):
 assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by|native_decide)\b',s)
 assert not re.search(r'^\s*(?:public\s+|private\s+)?axiom\s',s,re.M)

def require_exact_markers(texts):
 f=texts[PREFIX+'Functions'];c=texts[PREFIX+'Consumers'];d=texts[PREFIX+'DefiningInstances']
 for marker in [
  '.primRec (oneFunction 0) (.zero 2)',
  '.primRec (.zero 0) (.proj (0 : Fin 2))',
  '.primRec (.proj (0 : Fin 2)) (.proj (3 : Fin 4))',
  'finCase (.proj (0 : Fin 2)) (finCase (oneFunction 2) (fun _ => .proj (1 : Fin 2)))',
  'projection_at (3 : Fin 4)', 'termSubstAppFinCase, termSubstFinCase',
  'composition_at conditionalFunction fs args',
  'exact one_at args']:
  assert marker in f,marker
 for marker in [
  '.goodstein tripleZeroTestTerm zeroTestTerm Term.zero',
  'triple_base triple_step triple_comparator_step',
  '.goodstein selfImplicationTerm one one',
  'self_implication_base self_implication_step self_implication_comparator_step',
  'EquationDerivation.symm (zero_test_succ',
  'EquationDerivation.subst zero_test_triple (fun _ : Fin 1 => t)',
  'EquationDerivation.subst zero_test_self_implication (fun _ : Fin 1 => t)',
  'equationInContext (zero_test_triple_at t)',
  'equationInContext (zero_test_self_implication_at t)',
  'closedEquation (zero_test_triple_at t)',
  'closedEquation (zero_test_self_implication_at t)']:
  assert marker in c,marker
 for marker in ['StandardPRA.DefiningEquation.zero a','(.defining (.proj i))',
  '(.defining (.comp g fs))','StandardPRA.DefiningEquation.recZero g h',
  'StandardPRA.DefiningEquation.recSucc g h','termSubstAppFinCase, termSubstFinCase, termSubstSucc']:
  assert marker in d,marker
 assert c.count('.goodstein ')==2

def main():
 start=time.perf_counter();pins={}
 def pin(p,expected=None):
  value=sha(ROOT/p)
  if expected:assert value==expected,p
  pins[p]=value
  return value
 pin('targets/champions-manifest.json','9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7')
 parent_rel=PARENT.relative_to(ROOT).as_posix()+'/'
 parent_handoff=json.loads(read(PARENT/'handoff.json'))
 assert parent_handoff['status']=='SOURCE_PREPARED_PENDING_INDEPENDENT_REVIEW_AND_LEAN'
 parent_proof='9653225e1a3d90e416c033351c0955e5909a7b756de051be35b2f89e8c88d04e'
 assert parent_handoff['files']['source-proof.txt']==parent_proof
 pin(parent_rel+'handoff.json')
 for p,h in parent_handoff['files'].items():pin(parent_rel+p,h)
 for p,h in json.loads(read(PARENT/'input-pins.json')).items():pin(p,h)
 for p in ['AGENTS.md','lanes/pra-machine/pra12_boolean.py',
  'lanes/pra-machine/conventional-pra-calibration.txt','lanes/pra-machine/equation-calculus.txt',
  'lanes/pra-machine/pra12_equality_equivalence.py',
  'review/bb196-final-audit.json','lanes/bb196-lean-bb-bridge/sealed-source-identity-audit.json']:
  pin(p)
 sealed={
  'targets/NoUpperBound.lean':'4d5f3abd75285b9959cb13129922821545b8948b09c332f53bf0fc9d2e49c66f',
  'targets/NoValue.lean':'95fe08773b7959f91d3a40d50f0421e00785df1b9c04aaeeff6ef9b4bfe44953',
  'targets/TrueValueIndependent.lean':'9dabb4fe34f574c89147dd7f7cd7c3536c0d6b421671ac91c8c5ce971e1c7612'}
 for p,h in sealed.items():pin(p,h)
 manifest=json.loads(read(ROOT/'targets/champions-manifest.json'))
 assert len(manifest['anchors'])==8 and len(manifest['definitions'])==3
 banned={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
  pin(a['path'],a['full_file_sha256'])
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 new={PREFIX+n:BASE+SUFFIX+n+'.lean' for n in ['DefiningInstances','Functions','Consumers']}
 parent_check=json.loads(read(PARENT/'source-check.json'))
 overlay={m:d['path'] for m,d in parent_check['champion_import_closure'].items()}
 overlay.update(new);seen={};external=set()
 def visit(m):
  assert m not in banned,m
  if not m.startswith('Champion.'):external.add(m);return
  if m in seen:return
  p=overlay.get(m,'lanes/champion-lean-build/project/'+m.replace('.','/')+'.lean')
  pin(p);s=clean(read(ROOT/p));reject_forbidden(s)
  imports=re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M)
  seen[m]={'path':p,'sha256':pins[p],'imports':imports}
  for dep in imports:visit(dep)
 for m in new:visit(m)
 rows=[];decls={};texts={};proof_binders=[]
 for m,p in new.items():
  s=clean(read(ROOT/p));texts[m]=s
  assert not re.search(r'\b(Classical|choose|noncomputable|maxRecDepth|maxHeartbeats|opaque|structure|inductive)\b',s)
  stack=[];close={')':'(',']':'[','}':'{'}
  for ch in s:
   if ch in '([{':stack.append(ch)
   elif ch in ')]}':assert stack and stack.pop()==close[ch],p
  assert not stack,p
  decls[m]=[]
  for hit in re.finditer(r'^(def|theorem)\s+(\w+)',s,re.M):
   kind,name=hit.groups();decls[m].append({'name':name,'kind':kind})
   args=groups(s,hit.end())
   if m==PREFIX+'Consumers' and name not in ['zero_test_triple_at','zero_test_self_implication_at',
    'zero_test_triple_compiled','zero_test_self_implication_compiled',
    'zero_test_triple_closed','zero_test_self_implication_closed']:
    assert not args,('unexpected induction/consumer premise',name,args)
   for arg,typ,implicit in args:
    proof='EquationDerivation' in typ
    if proof:
     assert name in ['unary_congr','binary_congr'] and arg in ['p','q'],(name,arg,typ)
     proof_binders.append((name,arg));category='SOURCE_PROOF'
     consumption='Exact earlier equation child consumed by .congr at its finite coordinate; concrete consumers supply every child.'
    elif typ=='Nat':
     category='TYPING';consumption='Frozen finite source context or function arity; no positivity/inhabitation premise.'
    else:
     category='SOURCE_DATA';consumption='Actual frozen Function/Term, finite coordinate, argument vector or simultaneous substitution; used literally by the source construction.'
    rows.append({'module':m,'declaration':name,'binder':arg,'type':typ,'implicit':implicit,
     'classification':category,'consumption':consumption})
 assert proof_binders==[('unary_congr','p'),('binary_congr','p'),('binary_congr','q')]
 require_exact_markers(texts)
 negative={}
 def must_reject(name,thunk):
  try:thunk()
  except AssertionError:negative[name]='REJECTED_AS_EXPECTED';return
  raise AssertionError(('negative control accepted',name))
 must_reject('custom_axiom',lambda:reject_forbidden(texts[PREFIX+'Consumers']+'\naxiom injected : False\n'))
 must_reject('unregistered_hole',lambda:reject_forbidden(texts[PREFIX+'Consumers']+'\ndef injected : Nat := sorry\n'))
 wrong=dict(texts);wrong[PREFIX+'Functions']=wrong[PREFIX+'Functions'].replace('.primRec (.proj (0 : Fin 2)) (.proj (3 : Fin 4))','.primRec (.proj (0 : Fin 2)) (.proj (1 : Fin 4))')
 must_reject('wrong_conditional_parameter',lambda:require_exact_markers(wrong))
 wrong=dict(texts);wrong[PREFIX+'Consumers']=wrong[PREFIX+'Consumers'].replace('EquationDerivation.symm (zero_test_succ','EquationDerivation.refl (zero_test_succ')
 must_reject('missing_comparator_reversal',lambda:require_exact_markers(wrong))
 must_reject('draft_target_import',lambda:visit(next(iter(banned))))
 must_reject('changed_frozen_hash',lambda:pin('targets/champions-manifest.json','0'*64))
 counts={k:sum(x['classification']==k for x in rows) for k in ['TYPING','SOURCE_DATA','SOURCE_PROOF']}
 data={'status':'SOURCE_ONLY_NOT_ELABORATED','scope':'Every written top-level binder, including implicit arities. No leading Pi inputs, inductive/structure declarations, typeclass arguments or section variables. Proof-local lets and finite indices documented in source-proof.txt.',
  'declarations':decls,'binder_count':len(rows),'counts':{**counts,'EXCESS':0},'rows':rows,
  'proof_premises':'Only the three genuine congruence child binders; both Goodstein trees have no input binders.'}
 (OWNED/'binder-audit.json').write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 (OWNED/'input-pins.json').write_text(json.dumps(pins,indent=2)+'\n',encoding='utf-8')
 total_bytes=sum((ROOT/p).stat().st_size for p in new.values())
 tokens=sum(len(s.split()) for s in texts.values())
 assert total_bytes<3*1024*1024 and tokens<50000
 result={'status':STATUS,'dependency_status':'PARENT_SOURCE_PREPARED_PENDING_INDEPENDENT_REVIEW_AND_LEAN',
  'dependency_handoff_sha256':pins[parent_rel+'handoff.json'],'new_modules':{m:seen[m] for m in new},
  'champion_import_closure':seen,'external_import_frontier_not_recursively_checked':sorted(external),
  'declarations':sum(map(len,decls.values())),'binder_count':len(rows),'binder_counts':counts,
  'negative_controls':negative,'checked_pins':len(pins),'new_source_bytes':total_bytes,
  'lexical_source_tokens':tokens,'generated_terms':0,'actual_induction_trees':2,
  'new_datatypes_or_rules':0,'full_StandardPRA_translation':'OPEN',
  'general_equality_comparison':'OPEN','source_proof_execution':0,'Lean_Lake':0,
  'replays':0,'remote_actions':0,'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,
  'sealed_BB196_unchanged':3,'DRAFT_IMPORT_VIOLATIONS':0,'UNREGISTERED_SORRIES':0,
  'new_custom_axioms':0,'SEALED_THIS_TURN':0,'axiom_closure':'NOT_RUN',
  'elapsed_static_seconds':time.perf_counter()-start}
 assert result['elapsed_static_seconds']<25
 (OWNED/'source-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
 files=['source-proof.txt','check_source.py','binder-audit.json','input-pins.json','source-check.json']+[SUFFIX+n+'.lean' for n in ['DefiningInstances','Functions','Consumers']]
 handoff={'status':STATUS,'directory':BASE.rstrip('/'),'files':{p:sha(OWNED/p) for p in files},
  'dependency_handoff':parent_rel+'handoff.json','dependency_handoff_sha256':result['dependency_handoff_sha256'],
  'dependency_status':result['dependency_status'],'accepted_frontier_advanced':False,
  'main_exports':['zero_at','projection_at','composition_at','recursion_zero_at','recursion_succ_at',
   'zero_test_zero','zero_test_succ','predecessor_zero','predecessor_succ',
   'conditional_zero','conditional_succ','implication_def','implication_zero','implication_succ',
   'zero_test_triple','zero_test_self_implication','zero_test_triple_at','zero_test_self_implication_at',
   'zero_test_triple_compiled','zero_test_self_implication_compiled',
   'zero_test_triple_closed','zero_test_self_implication_closed'],
  'concrete_results':['N(0)=1','N(Sx)=0','Pred(0)=0','Pred(Sx)=x','C(0,a,b)=a','C(Sx,a,b)=b',
   'Imp(x,y)=C(x,1,y)','N(N(Nx))=N(x)','Imp(Nx,Nx)=1'],
  'declarations':result['declarations'],'binder_count':len(rows),'binder_counts':{**counts,'EXCESS':0},
  'checked_pins':len(pins),'new_source_bytes':total_bytes,'lexical_source_tokens':tokens,
  'static_seconds':result['elapsed_static_seconds'],'new_rules':0,'generated_terms':0,
  'builds':0,'source_execution':0,'replay':0,'remote_actions':0,'prior_or_frozen_edits':0,
  'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'sealed_BB196_unchanged':3,'SEALED_THIS_TURN':0,
  'remaining':['Independent source review of this packet and its pending induction dependency',
   'Separately authorized Lean elaboration and exact axiom/binder audit',
   'Subtraction/addition equations, diagonal subtraction and max identity',
   'General equality comparison, guarded substitution and recursive Booleanization',
   'Full original-formula induction witness and StandardPRA finite extraction',
   'Actual closed contradiction producer and frozen endpoint assembly']}
 (OWNED/'handoff.json').write_text(json.dumps(handoff,indent=2)+'\n',encoding='utf-8')
 assert sum(p.stat().st_size for p in OWNED.rglob('*') if p.is_file())<3*1024*1024
 print(json.dumps({k:result[k] for k in ['status','declarations','binder_count','binder_counts','checked_pins','new_source_bytes','lexical_source_tokens','elapsed_static_seconds']}))
if __name__=='__main__':main()
