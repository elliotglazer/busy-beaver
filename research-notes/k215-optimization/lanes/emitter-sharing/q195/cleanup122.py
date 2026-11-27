"""Exhaustive five-factor local association at the new cleanup only."""
from pathlib import Path
from functools import lru_cache
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent;O=H/'cleanup122';O.mkdir(exist_ok=True)
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import baseline as e
from ci1_tail_guard import ci1_bad_sites
P=L/'integration/q195/q-binary-unguarded.sites.json';rows=json.loads(P.read_text());t=e.s.tree(rows);path='101010011';old=e.s.subtree(t,path)
body,clears=old[0];end=old[1];c3,c4=clears[0];c5=clears[1]
assert c3==(('CD',3),('CC',1))and c4==(('CD',4),('CC',1))and c5==(('CD',5),('CC',1))and end==('CB',1)
factors=(body,c3,c4,c5,end)
@lru_cache(None)
def ass(a,b):
 if b-a==1:return (factors[a],)
 return tuple((x,y)for m in range(a+1,b)for x in ass(a,m)for y in ass(m,b))
def subat(q,p,new):
 if not p:return new
 return(subat(q[0],p[1:],new),q[1])if p[0]=='0'else(q[0],subat(q[1],p[1:],new))
def find(q,w,p=''):
 if q==w:yield p
 if not e.s.leaf(q):yield from find(q[0],w,p+'0');yield from find(q[1],w,p+'1')
basegraph=e.s.graph_intervals(rows);cases=[]
for ix,candidate in enumerate(ass(0,5)):
 if list(find(candidate,body))!=['00']:continue
 nt=subat(t,path,candidate);rr=e.s.sites(nt)
 assert [x[1:]for x in rr]==[x[1:]for x in rows]
 # Outside exactly the 6 clears and final CB, source paths remain identical.
 assert rr[:2437]==rows[:2437] and rr[2444:]==rows[2444:]
 valid=e.s.graph_intervals(rr)==e.s.graph_arithmetic(rr)[0]==basegraph
 metrics=e.s.metrics(nt);bad=ci1_bad_sites(rr)
 occurrences=list(find(nt,c5));compatible=all(p.endswith('0')for p in occurrences)
 rec={'shape_index':ix,'same_CFG':valid,'metrics':metrics,'clear5_paths':occurrences,'all_clear5_contexts_compatible':compatible,'ci1_bad':bad}
 if valid and compatible and not bad and metrics['maximum_zero_run']<=6:
  raw=e.s.compact(rr);fn=O/f'cleanup122-{ix}.sites.json';fn.write_bytes(raw);rec.update(path=str(fn),sha256=hashlib.sha256(raw).hexdigest())
 cases.append(rec)
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(P.read_bytes()).hexdigest(),'scope':'Only five-factor cleanup association; exact preceding body and all other source paths preserved; no table synthesis.','cases':cases}
(O/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
