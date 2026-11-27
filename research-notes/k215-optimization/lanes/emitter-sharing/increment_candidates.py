from pathlib import Path
import sys,json,hashlib,collections
HERE=Path(__file__).resolve().parent;PA=HERE.parent/'formula-encoding'/'pa196-backend';sys.path[:0]=[str(PA),str(HERE)];import baseline as e;from pa_retention import examine
OUT=HERE/'increment-commutation';c=json.loads((OUT/'census.json').read_text());BASE=Path(c['source']);raw=BASE.read_bytes();assert hashlib.sha256(raw).hexdigest()==c['source_sha256'];rows=json.loads(raw);g=e.s.graph_intervals(rows);families=[(8,6),(7,6),(1,6)];results=[]
for mask in range(1,8):
 selected=[x for x in c['pairs']if mask&(1<<families.index(tuple(x['regs'])))];new=[r.copy()for r in rows];changed=[]
 for pair in selected:
  i=pair['i'];assert i not in changed and i+1 not in changed;new[i][2],new[i+1][2]=new[i+1][2],new[i][2];changed +=[i,i+1]
 ng=e.s.graph_intervals(new);assert ng==e.s.graph_arithmetic(new)[0];assert all(a[1]==b[1]for a,b in zip(g,ng));assert all(g[i]==ng[i]for i in range(len(g))if i not in changed)
 for pair in selected:
  i=pair['i'];assert g[i][0]==ng[i+1][0] and g[i+1][0]==ng[i][0]
 fn='commute-'+str(mask)+'.json';data=e.s.compact(new);(OUT/fn).write_bytes(data)
 r=examine(OUT/fn);r.update(mask=mask,register_families=[families[i]for i in range(3)if mask&(1<<i)],pairs_changed=len(selected),sha256=hashlib.sha256(data).hexdigest(),ci1_tail_failures=[i for i,(p,o,a)in enumerate(new)if o=='CI'and a==1 and p.endswith('000000')]);results.append(r);print(json.dumps({k:v for k,v in r.items()if k not in ('forced_universal','incompatible_old')}),flush=True)
(OUT/'candidates.json').write_text(json.dumps(results,indent=2)+'\n')
