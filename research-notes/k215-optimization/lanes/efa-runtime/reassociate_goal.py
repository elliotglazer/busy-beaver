from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
raw=(HERE/'efa20-runtime-0.sites.json').read_bytes();rows=json.loads(raw);tree=p.s.tree(rows)
def onlyinc(t):return t==('CI',6) if p.s.leaf(t) else onlyinc(t[0]) and onlyinc(t[1])
def rewrite(t):
 if p.s.leaf(t):return t
 a,b=map(rewrite,t)
 if onlyinc(a) and p.sp.boundary(b)[1]==0:
  for _ in range(p.sp.size(a)):b=(('CI',6),b)
  return b
 return a,b
new=rewrite(tree);nr=p.s.sites(new)
assert p.flat(new)==p.flat(tree)
assert p.s.graph_intervals(nr)==p.s.graph_intervals(rows)==p.s.graph_arithmetic(nr)[0]
assert not[(i,path)for i,(path,op,arg)in enumerate(nr)if(op,arg)==('CI',6)and path.endswith('1')]
data=p.s.compact(nr);out=HERE/'efa20-left-inc6.sites.json';out.write_bytes(data)
r={'source_sha256':hashlib.sha256(data).hexdigest(),'baseline_sha256':hashlib.sha256(raw).hexdigest(),'metrics':p.s.metrics(new),'full_word_CFG_equal':True,'new_CI6_polarity_removed':True}
(HERE/'left-inc6.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
