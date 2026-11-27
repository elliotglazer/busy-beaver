"""Independent pin/import/text audit only. No Lean, source execution or producer checker."""
from pathlib import Path
import hashlib, json, re, time
OWNED = Path(__file__).resolve().parent
ROOT = OWNED.parents[3]
BASE = 'lanes/k214-lean/source-completion-20261119/total-command/'
PINS = {
 'targets/champions-manifest.json': '9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
 BASE+'handoff.json':'c0a951d2cebccba1ff64b291f5dcffafe26995cc88745dab7888985abe8a2561',
 BASE+'Champion/K214/Source/TotalCommand.lean':'0d133fb34e76358899baab200646b0d492431aa9d58b923b6d021e2b04b560ab',
 BASE+'Champion/K214/Source/CommandScheduler.lean':'b3999928c1fc199f550ab6ff2c3f68547746e6b257b24b962528c1a5fee1baaf',
 BASE+'source-proof.txt':'6bd835ec4f336b0b30b764782c2dadcb68cc7c3475a471179e8f5a540d2880a6',
 BASE+'source-check.json':'de16bea797d4eb9b5514ce56bb83de87ed28c9c7fb51929e09ea441f0d3d5031',
 BASE+'future-compilation-map.json':'b6318eb9a047a5878ce60fd41f9f29e8df792b9f4235cf68e56daae9ffbb078f',
 BASE+'check-total-source.mjs':'20843c25c14ceb62350be384b61cd94ef5dc1322b00599791517acc66ff249b7',
 'lanes/k214-lean/source-completion-20261119/mp-command/handoff.json':'428b84ded727c2ce987e548317e7cdc0a83f4c64219df948cb9d8073d2ca42e1',
 'lanes/efa-lean/source-completion-20261119/k214-mp-independent-review/independent-review.txt':'ce4b79db2ba80817599f3043180177d4d163ce417d5cfcf0dfa5b43f982547bd',
 'lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json':'cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb',
}
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def clean(s):
 out=[]; i=0; depth=0
 while i<len(s):
  if s[i:i+2]=='/-': depth+=1; i+=2
  elif depth and s[i:i+2]=='-/': depth-=1; i+=2
  elif depth:
   if s[i]=='\n': out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i); i=len(s) if j<0 else j
  else: out.append(s[i]); i+=1
 assert not depth
 return ''.join(out)
def imports(s): return re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',clean(s),re.M)
def main():
 start=time.perf_counter()
 checked={}
 def pin(path,expected=None):
  got=digest(ROOT/path)
  if expected: assert got==expected, path
  checked[path]=got
 for path,h in PINS.items(): pin(path,h)
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text())
 forbidden={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256'])
  assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']: pin(d['path'],d['sha256'])
 mapping=json.loads((ROOT/(BASE+'future-compilation-map.json')).read_text())['orderedChampionModules']
 module_map={x['module']:x for x in mapping}
 assert len(module_map)==len(mapping)==44
 for item in mapping: pin(item['path'],item['sha256'])
 seen=set(); edges={}; external=set(); bad=[]
 def visit(name):
  assert name not in forbidden,name
  if not name.startswith('Champion.'):
   external.add(name); return
  if name in seen: return
  assert name in module_map, name
  seen.add(name)
  path=module_map[name]['path']
  s=clean((ROOT/path).read_text(encoding='utf-8-sig'))
  if re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by)\b',s): bad.append(path)
  if re.search(r'^\s*(?:public\s+)?axiom\s',s,re.M): bad.append(path)
  edges[name]=imports(s)
  for target in edges[name]: visit(target)
 for name in ['Champion.K214.Source.TotalCommand','Champion.K214.Source.CommandScheduler']: visit(name)
 assert seen==set(module_map), (set(module_map)-seen,seen-set(module_map))
 assert not bad,bad
 external_paths={}
 for name in sorted(external):
  candidates=[ROOT/'lanes/bb196-lean-build/pa196'/Path(name.replace('.','/')+'.lean'),ROOT/'lanes/champion-lean-build/project'/Path(name.replace('.','/')+'.lean')]
  hits=[p for p in candidates if p.is_file()]
  if hits:
   path=hits[0].relative_to(ROOT).as_posix(); pin(path); external_paths[name]=path
 for path in ['lanes/bb196-lean-build/pa196/M6/Source/Enumeration.lean','lanes/bb196-lean-build/pa196/M6/Source/Semantics.lean','lanes/bb196-lean-build/pa196/PA196/Commands/Store.lean']:
  pin(path)
 handoff=json.loads((ROOT/(BASE+'handoff.json')).read_text())
 new=[]
 for item in handoff['moduleMap']:
  pin(item['path'],item['sha256'])
  s=clean((ROOT/item['path']).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(native_decide|set_option)\b',s),item['path']
  new.append({'path':item['path'],'sha256':digest(ROOT/item['path']),'declarations':re.findall(r'^\s*(?:def|theorem|inductive)\s+(\w+)',s,re.M)})
 total=clean((ROOT/handoff['moduleMap'][0]['path']).read_text(encoding='utf-8-sig'))
 sched=clean((ROOT/handoff['moduleMap'][1]['path']).read_text(encoding='utf-8-sig'))
 for call in ['shift_command_steps n l tail s hseed','mp_command_steps n l x tail s hseed','ax_command_steps n l c x y tail s hseed']:
  assert call in total,call
 assert sched.count(':= total_command_steps n l s')==2
 assert 'halted_command_steps n l s hs' in sched and 'normal_command_steps n l s out hs' in sched
 report={'status':'INDEPENDENT_STATIC_SOURCE_PASS_NOT_ELABORATION','review_verdict':'SOURCE_REVIEW_PASS_PENDING_LEAN','new_modules':new,'champion_import_modules':len(seen),'champion_import_edges':edges,'external_import_frontier':external_paths,'external_frontier_not_recursively_audited':sorted(external),'pins':checked,'frozen_anchors_unchanged':len(manifest['anchors']),'frozen_meanings_unchanged':len(manifest['definitions']),'placeholder_or_custom_axiom_hits_checked_champion_closure':bad,'actual_branch_calls':3,'total_trace_consumers':2,'unconditional_case_consumer':True,'new_source_rows':0,'source_instruction_replay':False,'prior_row_identity_scope':'Inherited source acceptance at exact Program/source/MP pins; not replayed here','source_only_binder_review':'12 theorem declarations: 36 explicit binders, 33 data, 3 computational case premises, all addressed in independent-review.txt','builds':0,'kernel_axiom_check':'NOT_RUN','remote_requests':0,'sealed_this_turn':0,'checker_elapsed_seconds':time.perf_counter()-start,'scope':'Static source and pin audit. Import frontier and source acceptance are not elaboration or complete axiom closure.'}
 print(json.dumps(report,indent=2))
if __name__=='__main__': main()
