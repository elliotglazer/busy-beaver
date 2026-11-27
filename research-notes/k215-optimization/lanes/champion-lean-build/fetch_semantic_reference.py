from pathlib import Path
import hashlib,json,re,time,urllib.request,concurrent.futures
ROOT=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
OUT=ROOT/'lanes/champion-lean-build/semantic-reference';OUT.mkdir(exist_ok=True)
PIN='c9dc79323429112c698100f3226a6e4d56c8b782'
ROOTS=['BusyBeaver.ZFC.KIndisc222','BusyBeaver.ZFC.KLowerQHyp','BusyBeaver.ZFC.KUpper222','BusyBeaver.ZFC.ConstructibleChoice']
MAP={'BusyBeaver.':'Computability/BusyBeaver/Lean/','FirstOrder.':'Logic/FirstOrder/Lean/','ZF.':'SetTheory/ZF/Lean/','BoundedZFCConsistency.':'SetTheory/BoundedConsistency/Lean/'}
def relpath(module):
 for prefix,base in MAP.items():
  if module.startswith(prefix):return base+module.replace('.','/')+'.lean'
 return None
def fetch(module):
 rel=relpath(module);dest=OUT/rel
 if dest.exists():data=dest.read_bytes();mode='retained'
 else:
  url='https://raw.githubusercontent.com/VladimirReshetnikov/ProveIt/'+PIN+'/'+rel
  with urllib.request.urlopen(url,timeout=20) as r:data=r.read(512*1024+1)
  if len(data)>512*1024:raise ValueError('per-source 512KiB bound')
  dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data);mode='fetched'
 text=data.decode('utf-8-sig')
 imports=[]
 for line in text.splitlines():
  m=re.match(r'\s*(?:public\s+)?import\s+([^\n]+)',line)
  if m:
   imports.extend(x for x in m.group(1).split('--')[0].split() if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',x))
 return {'module':module,'source':rel,'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'imports':imports,'mode':mode}
queue=set(ROOTS);seen={};external=set();failures={};start=time.monotonic();total=0
while queue:
 if len(seen)+len(queue)>150 or total>8*2**20 or time.monotonic()-start>180:break
 batch=sorted(queue);queue.clear()
 with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
  tasks={pool.submit(fetch,m):m for m in batch}
  for future in concurrent.futures.as_completed(tasks):
   module=tasks[future]
   try:
    row=future.result();seen[module]=row;total+=row['bytes']
    for dep in row['imports']:
     if relpath(dep):
      if dep not in seen and dep not in failures:queue.add(dep)
     else:external.add(dep)
   except Exception as ex:failures[module]=str(ex)
 queue.difference_update(seen);queue.difference_update(failures)
 rec={'pin':PIN,'roots':ROOTS,'modules':seen,'external_modules':sorted(external),'failures':failures,'remaining':sorted(queue),'source_bytes':total,'seconds':round(time.monotonic()-start,2),'scope':'Pinned read-only source acquisition only. Not compiled or ported.'}
 (OUT/'manifest.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps({'modules':len(seen),'remaining':len(queue),'failures':failures,'source_bytes':total}),flush=True)
print('REFERENCE_MANIFEST='+str(OUT/'manifest.json'))
