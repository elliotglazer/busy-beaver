"""Search literal entry replacements; every accepted change needs whole-table replay."""
from pathlib import Path
import sys,json
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R))
import transplant as x
import runtime_footprint as rt
T=dict(x.N); rows=x.newrows;cfg=x.s.graph_intervals(rows);rt.b.T=T
def check(i,limit=1800):
 path,op,arg=rows[i]
 for branch in([True,False]if op=='CD'else[None]):
  br=(rt.physical[arg],branch)if branch is not None else None
  eff=('inc',rt.physical[arg])if op=='CI'else('dec',rt.physical[arg])if op=='CD'and not branch else('none',)
  dest=rows[cfg[i][1][0 if branch is not False else 1]][0]if op!='CH'else''
  want=rt.norm(tuple(rt.BIT(int(a))for a in dest)+(rt.RUN(0,1,64+(int(op=='CD'and branch is False))-len(dest)),rt.BIT(1),rt.BOX(('plain',eff))))
  z=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(a))for a in path)+(rt.RUN(0,1,64-len(path)),rt.BIT(1),rt.BOX(rt.NONE)));moved=False
  try:
   for tick in range(limit):
    if moved and op=='CH'and z[0]==254:break
    if moved and z[:2]==(84,False)and rt.normL(z[2])==rt.normL((rt.BIT(1),))and rt.norm(z[3])==want:break
    z,m=rt.step(z,br,[]);moved|=m
   else:return False
  except Exception:return False
 return True
groups,ps=x.pa.b.decoder_map(T,x.new);parents={p:q for q,paths in ps.items()for p in paths}
report=[]
for sites in ([6220],[6342,6344,6346],[6347]):
 i=sites[0];p,op,a=rows[i];key=parents[p[:-1]],int(p[-1]);old=T[key]
 candidates=list(x.leafacts[(op,a),key[1]])
 candidates +=[(w,d,q)for w in (key[1],1-key[1])for d in (1,-1)for q in sorted({k[0]for k in T}|{254})]
 done=False
 for act in dict.fromkeys(candidates):
  T[key]=act
  if all(check(j)for j in sites):
   report.append({'sites':sites,'key':key,'old':old,'new':act});done=True;print(json.dumps(report[-1]),flush=True);break
 if not done:T[key]=old;print(json.dumps({'unrepaired':sites}),flush=True)
out=R/'experiments/direct7-repaired';out.mkdir(exist_ok=True)
(out/'candidate.native.tm').write_bytes(x.pa.b.table_bytes(T,start=74))
(out/'source.sites.json').write_bytes(x.s.compact(rows))
(out/'repairs.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
