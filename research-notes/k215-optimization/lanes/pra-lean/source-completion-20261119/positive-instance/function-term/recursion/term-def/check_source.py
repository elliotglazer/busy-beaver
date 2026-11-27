"""Bounded static pins/imports/binders only; no Lean or proof/source execution."""
from pathlib import Path
import json,hashlib,re,time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[6]
BASE=OWNED.relative_to(ROOT).as_posix()+'/'
REC='lanes/pra-lean/source-completion-20261119/positive-instance/function-term/recursion/'
TERM='lanes/pra-lean/source-completion-20261119/positive-instance/function-term/'
TUP='lanes/pra-lean/source-completion-20261119/positive-instance/'
PREFIX='Champion.PRA243.Proof.EquationCompiler.'
PINS={
 'targets/champions-manifest.json':'9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
 REC+'handoff.json':'f2505f094a1e47e3b9de7824c2f43f9d2345e5cf13c171b7a65f9521eb81bd83',
 REC+'source-proof.txt':'020acec0ee83e25bb54b0733450bd055a1a67ad8864f579e9ced886b43858126',
 REC+'Champion/PRA243/Proof/EquationCompiler/RecursionEquations.lean':'f74d082ac2425c5725b1b68016582b3fee4b64fc71ce3faae16eb6a52495e035',
 REC+'Champion/PRA243/Proof/EquationCompiler/ParameterFreeRecursion.lean':'a0ed1177a36b043fd8990070f387898d44474587e9f97f94e2e8491cf362b2fe',
 TERM+'Champion/PRA243/Proof/EquationCompiler/FunctionCodes.lean':'d4662d6ca70afc1c5f20930ccca90cd21c8c5a67d3775a057798f81d13d55eae',
 TERM+'Champion/PRA243/Proof/EquationCompiler/TermCompilation.lean':'915541a7eacf04b60a8366814def255ff909eb0e9810b66dfbf7c7a7b476cea8',
 TUP+'Champion/PRA243/Proof/EquationCompiler/HornEquality.lean':'69771b69a40e6cb4d94b1d00e7b266c95849d07eef4f3128e98a290aea6939f8',
 TUP+'Champion/PRA243/Proof/EquationCompiler/PackedTuples.lean':'198428d0bd304803de07bbe5372ca15486c0dcf718e0c1db5904d367fb9d8ed2',
 'lanes/champion-lean-build/project/Champion/PRA243/Proof/RightIdentity.lean':'ee75246c48b80e0497d57e0baecc332eb1f2b2e6e141009f9bd0a4592a0f056f',
 'lanes/k214-lean/source-completion-20261119/pra-recursion-independent-review/review.txt':'3061f036b6218aba3aa9b3cf056f5d0148b61e1768e577ed1c97a01a51d7922f',
 'lanes/k214-lean/source-completion-20261119/pra-recursion-independent-review/review.json':'9e752fd942c0608b5fba44991f0498890add8baddcb5c3868f4e4f316f0ac8ea',
 'lanes/pra-lean/source-completion-20261119/efa-formula-negation-independent-review/pra-next-term-def-target.txt':'a3b714365629b240306cfd8672b623144fa1dca2ab3c045c394786f9ab5ae165',
 'review/champion-source-components-stage3-accepted-20261119.json':'78a91a21cafe0bca263f585bff031045d5aa811ceb666162e646b10bed158cb3',
}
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
def binders(s):
 result=[];decls=[]
 for match in re.finditer(r'^(def|theorem)\s+(\w+)',s,re.M):
  kind,name=match.groups();decls.append({'name':name,'kind':kind});i=match.end();stack=[];begin=None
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
     group=s[begin+1:i];names,typ=group.split(':',1)
     for arg in names.split():
      classification='SOURCE_PROOF' if arg=='d' else ('TYPING' if arg in ['k','n','m','a'] else 'SOURCE_DATA')
      result.append({'declaration':name,'binder':arg,'type':typ.strip(),'implicit':s[begin]=='{','classification':classification})
   i+=1
 return decls,result
def main():
 start=time.perf_counter();pins={}
 def pin(p,h=None):
  actual=sha(ROOT/p)
  if h:assert actual==h,p
  pins[p]=actual
 for p,h in PINS.items():pin(p,h)
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text())
 banned={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256']);assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 suffix='Champion/PRA243/Proof/EquationCompiler/'
 new={PREFIX+n:BASE+suffix+n+'.lean' for n in ['TermRecursionInstances','DefiningEquationInstances']}
 overlay={**new,**{PREFIX+n:REC+suffix+n+'.lean' for n in ['RecursionEquations','ParameterFreeRecursion']},**{PREFIX+n:TERM+suffix+n+'.lean' for n in ['FunctionCodes','TermCompilation']},**{PREFIX+n:TUP+suffix+n+'.lean' for n in ['HornEquality','PackedTuples']}}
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
 assert len(seen)==10
 allrows=[];alldecls={};texts={}
 for module,p in new.items():
  s=clean((ROOT/p).read_text(encoding='utf-8-sig'));texts[module]=s
  assert not re.search(r'\b(Classical|choose|noncomputable|maxRecDepth|maxHeartbeats|structure|inductive)\b',s)
  stack=[];close={')':'(',']':'[','}':'{'}
  for c in s:
   if c in '([{':stack.append(c)
   elif c in ')]}':assert stack and stack.pop()==close[c],p
  assert not stack,p
  decls,rows=binders(s);alldecls[module]=decls
  for row in rows:row['module']=module
  allrows.extend(rows)
 assert sum(map(len,alldecls.values()))==15
 assert len(allrows)==59,len(allrows)
 assert sum(r['classification']=='SOURCE_PROOF' for r in allrows)==3
 assert sum(r['classification']=='TYPING' for r in allrows)==22
 for row in allrows:
  if row['classification']=='SOURCE_PROOF':assert 'StandardPRA.DefiningEquation' in row['type']
  else:assert 'Derivation' not in row['type'] and 'DefiningEquation' not in row['type'],row
 dtext=texts[PREFIX+'DefiningEquationInstances']
 assert 'cases d with' in dtext
 for case in ['zero n','proj i','comp g fs','recZero g h','recSucc g h']:assert '| '+case+' =>' in dtext
 for consumer in ['zeroInstance n sigma','projectionInstance _ i sigma','compositionInstance _ g fs sigma','recursionZeroInstance g h sigma','recursionSuccInstance g h (sigma fzero)','termFinCaseEta sigma','definingEquationInstance d StandardPRA.Term.var','definingEquationInstance (k := 0) d']:
  assert consumer in dtext,consumer
 (OWNED/'input-pins.json').write_text(json.dumps(pins,indent=2)+'\n',encoding='utf-8')
 (OWNED/'binder-audit.json').write_text(json.dumps({'declarations':alldecls,'binder_count':59,'counts':{'SOURCE_DATA':34,'TYPING':22,'SOURCE_PROOF':3,'STANDING':0,'EXCESS':0},'source_proof_scope':'Only actual frozen DefiningEquation certificates; all aggregate outputs remain Nonempty in Prop. No desired Horn result premise.','rows':allrows},indent=2)+'\n',encoding='utf-8')
 print(json.dumps({'status':'SOURCE_PREPARED_PENDING_INDEPENDENT_REVIEW_AND_LEAN','new_modules':{m:seen[m] for m in new},'champion_import_closure':seen,'external_import_frontier_not_recursively_checked':sorted(external),'declarations':15,'binder_rows':59,'data_or_typing_inputs':56,'source_equation_proof_inputs':3,'recursion_instance_proof_inputs':0,'defining_equation_cases':5,'context_consumers':['definingEquationInContext','closedDefiningEquation'],'new_source_bytes':sum((ROOT/p).stat().st_size for p in new.values()),'lexical_source_tokens':sum(len(s.split()) for s in texts.values()),'generated_trace_terms':0,'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'DRAFT_IMPORT_VIOLATIONS':0,'UNREGISTERED_SORRIES':0,'SEALED_THIS_TURN':0,'builds':0,'replays':0,'remote_actions':0,'axiom_closure':'NOT_RUN','elapsed_seconds':time.perf_counter()-start},indent=2))
if __name__=='__main__':main()
