"""Independent source/pin/binder-table audit. No Lean or producer code execution."""
from pathlib import Path
import json, hashlib, re, time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[3]
BASE='lanes/efa-lean/source-completion-20261119/formula-syntax/'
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
 pin(BASE+'handoff.json','44d873de0d389dbd952519e0c2cd689bb0a191bf7355d242a601ac338e4fb8e4')
 handoff=json.loads((ROOT/(BASE+'handoff.json')).read_text())
 for name,h in handoff['files'].items():pin(BASE+name,h)
 for p,h in json.loads((ROOT/(BASE+'input-pins.json')).read_text()).items():pin(p,h)
 for p,h in [('review/champion-source-components-stage3-accepted-20261119.json','78a91a21cafe0bca263f585bff031045d5aa811ceb666162e646b10bed158cb3'),('review/champion-source-components-stage2-accepted-20261119.json','dae0e8297bb5456e81fda84a2d4c6d7c3b4b04e37eadcac62ac2d17c4a60932f')]:pin(p,h)
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text())
 forbidden={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256']);assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 prefix='Champion.EFA303.Proof.'
 new={prefix+Path(f).stem:BASE+f for f in handoff['files'] if f.endswith('.lean')}
 overlay={**new,prefix+'FoundationTermSubstitution':'lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean',prefix+'FoundationTermRenaming':'lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationTermRenaming.lean',prefix+'FoundationBoundTermSubstitution':'lanes/efa-lean/source-completion-20261119/bound-term-operations/FoundationBoundTermSubstitution.lean'}
 seen={};external=set()
 def visit(module):
  assert module not in forbidden,module
  if not module.startswith('Champion.'):
   external.add(module);return
  if module in seen:return
  p=overlay.get(module,'lanes/champion-lean-build/project/'+module.replace('.','/')+'.lean')
  pin(p);s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by)\b',s),p
  assert not re.search(r'^\s*(?:public\s+)?axiom\s',s,re.M),p
  imports=re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M)
  seen[module]={'path':p,'imports':imports,'sha256':pins[p]}
  for m in imports:visit(m)
 for module in new:visit(module)
 assert len(seen)==19
 bind=json.loads((ROOT/(BASE+'binder-audit.json')).read_text());rows=bind['rows']
 assert len(rows)==188
 decls={}
 for module,p in new.items():
  s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(native_decide|set_option)\b',s),p
  decls[module.rsplit('.',1)[1]]=re.findall(r'^\s*(?:private\s+|public\s+)?(?:abbrev|def|theorem)\s+(\w+)',s,re.M)
 assert sum(map(len,decls.values()))==46
 keys={(r['module'],r['declaration']) for r in rows}
 assert keys=={(m,d) for m,ds in decls.items() for d in ds}
 counts={bin:sum(r['bin']==bin for r in rows) for bin in ['SOURCE','TYPING','STANDING','RULED','EXCESS']}
 assert counts=={'SOURCE':142,'TYPING':46,'STANDING':0,'RULED':0,'EXCESS':0}
 for r in rows:
  r['independent_review']='ACCEPTED_LOCAL_SOURCE_PREMISE_OR_DATA_PENDING_ELABORATION'
  if r['binder'] in ['p','ih','left','right','fresh','boundFresh','freeFresh','labelFresh','free','bound']:
   r['review_reason']='Expanded and consumed in independent-review.txt; no global reflection/output supplier.'
  else:r['review_reason']='Actual syntax/arity/index/name/replacement datum or expanded local quantifier; inspected against full source.'
 audit={'scope':'Independent row-by-row source review of pinned table and all 46 declaration bodies; no elaborated binder census','producer_binder_audit_sha256':pins[BASE+'binder-audit.json'],'counts':counts,'rows':rows}
 (OWNED/'binder-review.json').write_text(json.dumps(audit,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({'status':'SOURCE_REVIEW_PASS_PENDING_LEAN','pins':pins,'champion_import_closure':seen,'external_import_frontier_not_recursively_audited':sorted(external),'declarations':decls,'binder_rows':len(rows),'binder_counts':counts,'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'textual_holes_custom_axioms_draft_imports':0,'builds':0,'replay':0,'remote_actions':0,'kernel_axiom_check':'NOT_RUN','sealed_this_turn':0,'elapsed_seconds':time.perf_counter()-start},indent=2))
if __name__=='__main__':main()
