"""Exact formula index scan only; does not accept any new proof/export."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];START=time.monotonic()
p=H/'inspect-old-side-u-frontier-v3.py';pin='2d6532b0983616c0b50455918fead8a9a5f35af80dd4dce537d6432eb72da517';assert hashlib.sha256(p.read_bytes()).hexdigest()==pin
s=p.read_text();assert s.count('\n# Index earlier proof')==1;e={'__file__':str(p)};exec(compile(s.split('\n# Index earlier proof')[0],str(p),'exec'),e)
ts=e['ts'];I=e['I'];goals=[I(a,b)for a,b in zip(e['cl1'],e['cl2'])];matches=[];scanned=[]
for stem in('0-1','2-3','4','5','6-7','8-9','10'):
 p=H/('native-old-side-ps-gamma'+stem+'-forward-certificate.json');raw=p.read_bytes();assert len(raw)<3*1048576;c=json.loads(raw);assert len(c['terms'])<50000
 pool={}
 for j,a in enumerate(c['terms']):pool.setdefault(tuple(a),[]).append(j)
 @lru_cache(None)
 def find(j):
  row=ts[j]
  if row[0]in('NUM','VAR'):return tuple(pool.get(row,[]))
  out=[]
  for a in find(row[1]):
   for b in find(row[2]):out.extend(pool.get((row[0],a,b),[]))
  return tuple(out)
 needed={g:set(find(v))for g,v in enumerate(goals)}
 found=[]
 for t in c['templates']:
  for g,ids in needed.items():
   if t['output']in ids:found.append({'clause':g,'template':t['name'],'template_output':True,'root':t['name']in c['roots'],'parameters':len(t['parameters'])})
  for j,r in enumerate(t['proof']):
   for g,ids in needed.items():
    if r['formula']in ids:found.append({'clause':g,'template':t['name'],'row':j,'rule':r['rule'],'parameters':len(t['parameters'])})
 scanned.append({'path':str(p.relative_to(W)),'sha256':hashlib.sha256(raw).hexdigest(),'rows':sum(len(t['proof'])for t in c['templates'])});matches.extend(found)
assert time.monotonic()-START<25 and len(ts)<50000
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'SOURCE_ONLY_REVERSE_OLD_PT_CLAUSE_INDEX_SCAN_NOT_PROOF','reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':pin,'scanned':scanned,'exact_reverse_clause_occurrences':matches,'seconds':time.monotonic()-START,'terms':len(ts),'scope':'Only seven completed input-clause libraries were searched by exact formula occurrence. A hit would still need actual native proof consumption/export; no inference from names or alpha-equivalence.'}
raw=(json.dumps(report,indent=2)+'\n').encode();out=H/'old-side-pt-available-rows-source-scan-v1.json'
with out.open('xb')as f:f.write(raw)
print(json.dumps({'sha256':hashlib.sha256(raw).hexdigest(),'matches':matches,'seconds':report['seconds'],'terms':len(ts)},indent=2))
