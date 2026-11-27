from pathlib import Path
import sys,json,time,hashlib
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as pa;import runtime_footprint as rt
original=dict(pa.T);rows=pa.rows;cfg=pa.s.graph_intervals(rows);by_path={p:i for i,(p,_,_)in enumerate(rows)}
# Both inherited108 continuations,13 continuation, and special outer CC3.
paths=['00000101','010011001','10001111','101011']
indices=[by_path[p]for p in paths]
def test(T,i):
 pa.T=T;path,op,arg=rows[i];assert op in('CB','CC')
 targets=set()
 dest=rows[cfg[i][1][0]][0]
 for extra in range(5):targets.add(rt.norm(tuple(rt.BIT(int(x))for x in dest)+(rt.RUN(0,1,64+extra-len(dest)),rt.BIT(1),rt.BOX(('plain',('none',))))))
 state=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x))for x in path)+(rt.RUN(0,1,64-len(path)),rt.BIT(1),rt.BOX(rt.NONE)));moved=False
 try:
  for tick in range(700):
   if moved and state[:2]==(84,False)and rt.normL(state[2])==rt.normL((rt.BIT(1),))and rt.norm(state[3])in targets:return True
   state,m=rt.step(state,None,[]);moved|=m
 except Exception:return False
 return False
rep=lambda q:108 if q==13 else q
base={(q,bit):(w,d,rep(z))for(q,bit),(w,d,z)in original.items()if q!=13}
start=time.monotonic();tested=0;found=[];stagecounts=[0]*len(indices)
for target in sorted({q for q,bit in base}):
 for direction in(-1,1):
  for write in(0,1):
   T=dict(base);T[108,1]=(write,direction,target);tested+=1
   good=True
   for j,i in enumerate(indices):
    if not test(T,i):good=False;break
    stagecounts[j]+=1
   if not good:continue
   out=HERE/f'duplicate13-{write}-{direction}-{target}';out.mkdir(exist_ok=False);raw=pa.b.table_bytes(T,start=74);(out/'candidate.native.tm').write_bytes(raw)
   found.append({'path':str(out),'states':len(T)//2,'sha256':hashlib.sha256(raw).hexdigest(),'continuation_action':[write,direction,target]})
   if len(found)>=2:break
  if len(found)>=2:break
 if len(found)>=2:break
report={'status':'LOCAL_HIT_REQUIRES_FULL_RUNTIME'if found else'NO_LOCAL_DUPLICATE13_FOLD','source_sha256':hashlib.sha256(pa.s.compact(rows)).hexdigest(),'parent_sha256':hashlib.sha256(pa.b.table_bytes(original,start=74)).hexdigest(),'tested':tested,'local_paths':paths,'stage_pass_counts':stagecounts,'found':found,'seconds':time.monotonic()-start,'scope':'Single duplicated-role13/108 merge with one continuation action varied; local source continuation checks only, no global claim.'}
(HERE/'duplicate13-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
