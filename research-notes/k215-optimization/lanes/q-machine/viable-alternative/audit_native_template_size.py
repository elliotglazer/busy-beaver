"""Read-only fixed-template size audit. Does not expand any proof tree."""
from pathlib import Path
from functools import lru_cache
import hashlib, json
ROOT=Path(__file__).resolve().parents[3]
p=ROOT/'lanes/k-schema/viable-alternative/native-exists-elim-certificate.json'
raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'
data=json.loads(raw); terms=data['terms']; sizes={}
for i,t in enumerate(terms):
 assert t[0] in ('NUM','VAR','I','Q','R','E')
 if t[0] not in ('NUM','VAR'):
  assert len(t)==3 and all(isinstance(x,int) and 0<=x<i for x in t[1:])
@lru_cache(None)
def depth(i):
 t=terms[i]
 return 0 if t[0] in ('NUM','VAR') else 1+max(depth(t[1]),depth(t[2]))
for template in data['templates']:
 count=0; bound=depth(template['output'])
 for row in template['proof']:
  rule=row['rule']; args=row['args']; bound=max(bound,depth(row['formula']))
  assert rule in ('MP','CALL','GEN','R8','H1','H2','H3','H4','H5','H6','SYM','GATE')
  if rule=='CALL':
   name,actuals,*_=args
   assert name in sizes
   child_count,child_depth=sizes[name]
   count+=child_count
   bound=max(bound,child_depth+max((depth(a) for a in actuals),default=0))
  else:
   count+=1
   if rule=='GEN':bound=max(bound,depth(args[0]))
   elif rule!='MP':
    for a in args:
     if isinstance(a,int):bound=max(bound,depth(a))
 sizes[template['name']]=(count,bound)
print(json.dumps({'certificate_sha256':hashlib.sha256(raw).hexdigest(),
 'templates':len(sizes),'max_expanded_fixed_rows':max(v[0] for v in sizes.values()),
 'max_conservative_numeric_depth':max(v[1] for v in sizes.values()),
 'new_roots':{k:sizes[k] for k in ('negationVacuityQuantifiedInput','implicationVacuityQuantifiedAntecedent','existsElimQuantifiedVacuity')},
 'scope':'Read-only conservative bounds for the pinned finite library only. No all-input compiler, global C/d certificate, validity replay, or proof expansion.'},indent=2))
