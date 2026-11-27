"""Census contextual aliases, role-directification signatures, and helper ownership."""
from pathlib import Path
import sys,json,itertools,hashlib
from collections import defaultdict
P=Path(__file__).parent;sys.path[:0]=[str(P.parent/'integration')]
import pa_context as e
import allocate_bounded as a
D=P.parent/'emitter-sharing/unfold1305-214';table=D/'candidate.native.tm';source=P.parent/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
T=e.b.read_table(table.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1));tree=e.s.tree(json.loads(source.read_text()));groups,paths=e.b.decoder_map(T,tree);entries=set(groups);aliases={q:ns for q,ns in groups.items() if len(ns)>1}
leafproofs=json.loads((P/'pa196-all-leaf-guards.json').read_text())['records'];proofs={(r['state'],r['read'],tuple(r['opcode'])):r for r in leafproofs if r['sufficient_suffixes']}
engine=json.loads((P/'pa196-normalized-runtime-rows.json').read_text());core={(r['q'],r['read'])for r in engine['protected_rows']};corestates={q for q,b in core};owners=defaultdict(set);node_rows={};role_records=[]
for q,ns in sorted(groups.items()):
 for n in sorted(ns,key=repr):
  ps=[p for p in paths[q] if e.s.subtree(tree,p)==n];helper=set();options=[];detail=[]
  for bit,ch in enumerate(n):
   if not e.s.leaf(ch):
    targets=set();traces=[]
    for pre in ps:
     z,tr=a.edge(T,q,pre,bit);assert z is not None;targets.add(z);helper.update(tr[1:]);traces.append(tr)
    opts=[(bit,1,z)for z in sorted(targets)] if len(targets)==1 else []
    detail.append({'bit':bit,'kind':'internal','targets':sorted(targets),'uniform_direct_target':len(targets)==1})
   else:
    opts=[T[q,bit]];r=proofs.get((q,bit,ch))
    if r and T[q,bit]==tuple(r['old_action']) and all(any(('1'+p).endswith(su)for su in r['sufficient_suffixes'])for p in ps):
     for case in r['cases']:helper.update(tuple(row[:2])for row in case['old_rows'][1:])
     ca=tuple(r['canonical_action'])
     if ca not in opts:opts.append(ca)
    detail.append({'bit':bit,'kind':'leaf','opcode':ch,'raw_action':T[q,bit],'actions':opts,'normalization_proved':len(opts)>1})
   options.append(opts)
  node_rows[q,n]=helper
  for h,b in helper:owners[h].add(q)
  if q not in aliases:continue
  reuse=[]
  for sig in itertools.product(*options):
   exact=[r for r in entries if r!=q and all(T[r,b]==sig[b]for b in(0,1))]
   reuse.append({'actions':sig,'existing_exact_entries':exact})
  role_records.append({'state':q,'role_sha256':hashlib.sha256(e.s.compact(e.s.sites(n))).hexdigest(),'source_prefix':ps[0],'source_occurrences':len(ps),'leaves':e.s.metrics(n)['leaf_occurrences'],'suffixes':sorted(set(('1'+p)[-3:]for p in ps)),'helpers':sorted({h for h,b in helper}),'helper_rows':sorted(helper),'branches':detail,'directification_options':reuse})
helper_records=[]
for h,qs in sorted(owners.items()):
 if not qs&set(aliases):continue
 helper_records.append({'state':h,'owners':sorted(qs),'alias_owners':sorted(qs&set(aliases)),'is_decoder_entry':h in entries,'is_protected_engine_state':h in corestates,'whole_state_releasable_if_owners_split':h not in entries and h not in corestates and h not in[74,84]})
trades=[];aq=sorted(aliases)
for mask in range(1,1<<len(aq)):
 selected={aq[i]for i in range(len(aq))if mask>>i&1};cost=sum(len(aliases[q])-1 for q in selected);released=[r['state']for r in helper_records if r['whole_state_releasable_if_owners_split']and set(r['owners'])<=selected]
 if released:trades.append({'split_aliases':sorted(selected),'added_entries':cost,'potential_helpers_released':released,'net_state_saving_upper_bound':len(released)-cost})
trades.sort(key=lambda r:(-r['net_state_saving_upper_bound'],len(r['split_aliases']),r['split_aliases']))
result={'scope':'Conservative dependency census. Direct branches are literal local prefix identities; optional leaf normalization requires the recorded local entry proof. Engine states and retained decoder-entry states cannot be counted as freed helpers. Rewiring incoming contextual aliases still requires exact occurrence analysis and full checks. This is not a candidate table.','table_sha256':hashlib.sha256(table.read_bytes()).hexdigest(),'aliases':len(aliases),'decoder_entry_states':len(entries),'alias_roles':len(role_records),'roles':role_records,'helpers':helper_records,'best_split_bounds':trades[:20]}
(P/'214-alias-helper-census.json').write_text(json.dumps(result,indent=2)+'\n');print('aliases',len(aliases),'roles',len(role_records));print('helpers',json.dumps(helper_records));print('bestbounds',json.dumps(trades[:4]));print('exact_reuse',json.dumps([{'state':r['state'],'leaves':r['leaves'],'option':o}for r in role_records for o in r['directification_options']if o['existing_exact_entries']]))
