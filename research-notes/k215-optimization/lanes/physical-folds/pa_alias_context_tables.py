"""Exact local decoder blocks plus conservative observed role guards.
Leaf behavior is deliberately not certified by decoder prefix checks.
"""
import sys,json,hashlib,itertools
from pathlib import Path
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import pa_context as e
s,b=e.s,e.b

def block(q,suffix,bit,limit=100):
 tape={i-len(suffix):int(c)for i,c in enumerate(suffix)};tape[0]=bit;before=dict(tape);h=0;trace=[]
 for _ in range(limit):
  if h==1:return {'ok':tape==before,'target':q,'steps':len(trace),'rows':[x[:2]for x in trace],'trace':trace,'restored':tape==before}
  if h not in tape or(q,tape[h])not in e.T:return {'ok':False,'reason':'outside_known_word','trace':trace}
  sym=tape[h];trace.append([q,sym,h]);w,d,q=e.T[q,sym];tape[h]=w;h+=d
 return {'ok':False,'reason':'step_bound','trace':trace}

def shortest_guards(q,n):
 groups={m:[('1'+p) for p in e.paths[q] if s.subtree(e.tree,p)==m] for m in e.groups[q]}
 for k in range(1,9):
  own={p[-k:]for p in groups[n]};other={p[-k:]for m,ps in groups.items()if m!=n for p in ps}
  if own.isdisjoint(other):return sorted(own)
 return groups[n]

records=[]
for q,ns in sorted(e.groups.items()):
 if len(ns)<2:continue
 for n in sorted(ns,key=lambda n:(s.metrics(n)['leaf_occurrences'],repr(n))):
  ps=[p for p in e.paths[q]if s.subtree(e.tree,p)==n];r={'state':q,'role_sha256':hashlib.sha256(s.compact(s.sites(n))).hexdigest(),'first_source_prefix':ps[0],'metrics':s.metrics(n),'observed_minimal_distinguishing_suffixes':shortest_guards(q,n),'leaf_children':[bit for bit,ch in enumerate(n)if s.leaf(ch)],'exact_internal_edge_cases':[]}
  for bits in itertools.product('01',repeat=3):
   suffix=''.join(bits);cases=[];ok=True
   for bit,ch in enumerate(n):
    if s.leaf(ch):continue
    z=block(q,suffix,bit);good=z['ok'] and ch in e.groups.get(z.get('target'),set())
    ok &=good;cases.append({'bit':bit,'matches_child_role':good,**z})
   if ok:r['exact_internal_edge_cases'].append({'suffix':suffix,'branches':cases})
  records.append(r)
result={'scope':'All-tape finite dispatch blocks for internal children only. Minimal suffix guards distinguish the observed inherited source roles; guards for leaf children additionally require the inherited primitive runtime contract. Do not treat empty branch checks as leaf correctness.','table_sha256':hashlib.sha256(e.b.table_bytes(e.T,start=74)).hexdigest(),'roles':records}
(HERE/'pa196-inherited-alias-contexts.json').write_text(json.dumps(result,indent=2)+'\n')
for r in records:
 print(r['state'],r['metrics']['leaf_occurrences'],'guard',r['observed_minimal_distinguishing_suffixes'],'internal-pass',[x['suffix']for x in r['exact_internal_edge_cases']],'leaf-needs-runtime',r['leaf_children'])
