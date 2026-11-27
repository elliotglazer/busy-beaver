from pathlib import Path
import price as p
import json,hashlib,time
E=p.e
from compile_k import reqsafe,safe
start=time.monotonic();reports=[]
for base in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
    tree=E.s.tree(json.loads((p.PA/base).read_text()));g=E.s.graph_intervals(E.s.sites(tree))
    _,nodes=E.parse(tree,2746,4108)
    hits=[(lo,hi)for f,lo,hi in nodes if f==reqsafe('b','c','c')]
    assert len(hits)==2,hits
    lo,hi=hits[-1]
    for swapped in [False,True]:
      f=p.point('b','c','c',swapped);tokens=E.postfix(f);length=sum(len(E.flat(E.mac[x]))for x in tokens)
      for split in [False,True]:
        toks=('Z','L'+tokens[0])+tokens[1:]if split else tokens
        t=p.optimize(tree,lo,hi,toks,width=4)
        rows=E.s.sites(t);gn=E.s.graph_intervals(rows);p.mapped_binding(g,gn,lo,hi,length)
        actual,_=E.parse(t,2746,4108+length-(hi-lo));assert len(actual)==1 and actual[0][0]==p.proposed('a','b','c',swapped)
        raw=E.s.compact(rows);filename=Path(base).stem+'-pointed-narrow-'+str(int(swapped))+str(int(split))+'.json';(p.HERE/filename).write_bytes(raw)
        r={'base':base,'swapped':swapped,'split':split,'old_request_span':[lo,hi],'metrics':E.s.metrics(t),'filename':filename,'sha256':hashlib.sha256(raw).hexdigest()};reports.append(r);print(json.dumps(r),flush=True)
(p.HERE/'narrow-result.json').write_text(json.dumps({'seconds':time.monotonic()-start,'results':reports},indent=2)+'\n')
