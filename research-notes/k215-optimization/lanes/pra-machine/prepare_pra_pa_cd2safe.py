"""Make all increment-register6 leaves use an available left-bit entry."""
from pathlib import Path
import json,hashlib
import pra_emitter as m
s=m.s
root=Path(__file__).parent
oldrows=json.loads((root/'pra-iter12-cd2safe-driver.sites.json').read_text());old=s.tree(oldrows)
inserted=[];wrapped=[]
def go(t,p=''):
 if s.leaf(t):
  if t==('CI',6) and p.endswith('1'):
   inserted.append(p+'01');wrapped.append(p);return ((t,('CB',1)),('CH',None))
  return t
 return go(t[0],p+'0'),go(t[1],p+'1')
new=go(old);newrows=s.sites(new);cfg=s.graph_intervals(newrows);assert cfg==s.graph_arithmetic(newrows)[0]
newindex={p:i for i,(p,_,_)in enumerate(newrows)}
mapping={i:newindex[p+'00' if p in wrapped else p]for i,(p,_,_)in enumerate(oldrows)}
reverse={v:k for k,v in mapping.items()};skip={newindex[p]for p in inserted}
oldcfg=s.graph_intervals(oldrows)
def collapse(i):
 while i in skip:i=cfg[i][1][0]
 return reverse[i]
for i,(effect,targets) in enumerate(oldcfg):
 effect2,targets2=cfg[mapping[i]]
 assert effect==effect2 and targets==[collapse(z)for z in targets2], (i,oldrows[i],effect,effect2,targets,[collapse(z)for z in targets2])
raw=(json.dumps(newrows,separators=(',',':'))+'\n').encode('ascii')
(root/'pra-pa-cd2safe-source.sites.json').write_bytes(raw)
report={'status':'EXACT_STUTTERING_CFG_EQUIVALENCE','inserted_identity_controls':len(inserted),'metrics':s.metrics(new),'source_sha256':hashlib.sha256(raw).hexdigest()}
(root/'pra-pa-cd2safe-source.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))


