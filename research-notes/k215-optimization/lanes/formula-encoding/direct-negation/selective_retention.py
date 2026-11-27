from pathlib import Path
import sys,json,hashlib,time,inspect
HERE=Path(__file__).resolve().parent;LANES=HERE.parent.parent
sys.path[:0]=[str(LANES/'formula-encoding/pa196-backend'),str(LANES/'emitter-sharing')]
import baseline as e
import pa_retention as r
source=inspect.getsource(r.examine).replace("return {'source':path.name,","return {'source':path.name,'retained1339':[e.sp.size(n)for n in fixed if1339 in fixed[n]],")
source=source.replace('if1339','if 1339');ns=dict(r.__dict__);exec(source,ns);examine=ns['examine']
base=HERE.parent/'pa196-backend/pa-round2-0-0-h5swap.json';tree=e.s.tree(json.loads(base.read_text()));spans=json.loads((HERE/'result.json').read_text())['records'][0]['old_spans'];n=e.sp.serial([e.N['node37'],('CI',1),e.N['node64']])
start=time.monotonic();records=[];candidates=[]
for mask in range(1,128):
 edits={(lo,hi):n for i,(lo,hi)in enumerate(spans)if mask>>i&1};t=e.sp.apply_closed_splices(tree,edits);m=e.s.metrics(t);rec={'mask':mask,'metrics':m};records.append(rec)
 if m['dag_nodes']<=198 and m['maximum_zero_run']<=6:candidates.append((mask,t,rec))
print('DAG census',len(records),'minimum',min(x['metrics']['dag_nodes']for x in records),'qualifying',len(candidates),flush=True)
for mask,t,rec in candidates:
 path=HERE/'selective-preview.json';raw=e.s.compact(e.s.sites(t));path.write_bytes(raw);ret=examine(path);rec.update(file=path.name,sha256=hashlib.sha256(raw).hexdigest(),retention={k:ret[k]for k in ['new_roles','fixed_roles','fixed_states','retained1339']})
 if ret['new_roles']<=54:
  saved=HERE/f'selective-{mask}.json';saved.write_bytes(raw);rec['file']=saved.name;print(json.dumps(rec),flush=True)
(HERE/'selective-retention-result.json').write_text(json.dumps({'seconds':time.monotonic()-start,'records':records},indent=2)+'\n')
