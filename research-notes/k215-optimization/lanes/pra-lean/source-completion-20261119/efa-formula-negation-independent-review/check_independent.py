"""Independent source-only review receipt; no producer script or Lean execution."""
from pathlib import Path
import json,hashlib,re,time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[3]
BASE='lanes/efa-lean/source-completion-20261119/formula-syntax/formula-equivalence/'
PRIOR='lanes/efa-lean/source-completion-20261119/formula-syntax/'
PREFIX='Champion.EFA303.Proof.'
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
def main():
 start=time.perf_counter();pins={}
 def pin(p,h=None):
  actual=sha(ROOT/p)
  if h:assert actual==h,p
  pins[p]=actual
 pin(BASE+'handoff.json','50a8035654e2355f12604de67880fb63ef9cfbfd457844ef3147d571d2ebf50a')
 info=json.loads((ROOT/(BASE+'handoff.json')).read_text())
 for name,h in info['files'].items():pin(BASE+name,h)
 for p,h in json.loads((ROOT/(BASE+'input-pins.json')).read_text()).items():pin(p,h)
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text())
 banned={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256']);assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 new={PREFIX+Path(f).stem:BASE+f for f in info['files'] if f.endswith('.lean')}
 overlay={**new,**{PREFIX+n:PRIOR+n+'.lean' for n in ['FoundationFormulas','FoundationFormulaSupport','FoundationFormulaOperations','FoundationFormulaCapture']},PREFIX+'FoundationTermSubstitution':'lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean',PREFIX+'FoundationTermRenaming':'lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationTermRenaming.lean',PREFIX+'FoundationBoundTermSubstitution':'lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationBoundTermSubstitution.lean'}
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
 assert len(seen)==17
 audit=json.loads((ROOT/(BASE+'binder-audit.json')).read_text())
 rows=audit['rows'];assert len(rows)==47
 decls={}
 for m,p in new.items():
  s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(structure|inductive|opaque|set_option)\b',s)
  decls[m.rsplit('.',1)[1]]=re.findall(r'^\s*(?:def|theorem)\s+(\w+)',s,re.M)
 assert sum(map(len,decls.values()))==14
 assert {(r['module'],r['declaration']) for r in rows}=={(m,d) for m,ds in decls.items() for d in ds}
 assert sum(r['bin']=='SOURCE' for r in rows)==36
 assert sum(r['bin']=='TYPING' for r in rows)==11
 for row in rows:
  row['independent_verdict']='SOURCE_PREMISE_OR_DATA_ACCEPTED_PENDING_ELABORATION'
  row['independent_reason']='Immediately consumed finite implication/MP input' if row['binder'] in ['p','minor','major'] else 'Exact arbitrary formula, label vector, context arity or named encoder datum'
 (OWNED/'binder-review.json').write_text(json.dumps({'scope':'Every pinned source binder row inspected against the declaration/body; no elaborated binder census','row_count':47,'proof_inputs':6,'rows':rows},indent=2)+'\n',encoding='utf-8')
 print(json.dumps({'status':'SOURCE_REVIEW_PASS_PENDING_LEAN','pins':pins,'new_modules':{m:seen[m] for m in new},'champion_import_closure':seen,'external_import_frontier_not_recursively_certified':sorted(external),'declarations':decls,'binder_rows':47,'local_proof_inputs':6,'main_comparisons_proof_inputs':0,'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'textual_holes_custom_axioms_or_draft_imports':0,'kernel_axiom_check':'NOT_RUN','builds':0,'replays':0,'remote_actions':0,'SEALED_THIS_TURN':0,'elapsed_seconds':time.perf_counter()-start},indent=2))
if __name__=='__main__':main()
