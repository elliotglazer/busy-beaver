from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'horn-rho-deletion'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e

def walk(t,p='',lo=0):
 if e.s.leaf(t):return
 hi=lo+e.sp.size(t);yield p,t,lo,hi
 yield from walk(t[0],p+'0',lo)
 yield from walk(t[1],p+'1',lo+e.sp.size(t[0]))
def replace(t,p,n):
 if not p:return n
 return(replace(t[0],p[1:],n),t[1])if p[0]=='0'else(t[0],replace(t[1],p[1:],n))
result=[]
for name in ['pra','efa']:
 raw=(O/(name+'-readers-only.sites.json')).read_bytes();old=e.s.tree(json.loads(raw));hits=[(p,t)for p,t,lo,hi in walk(old)if(lo,hi)==(71,99)];assert len(hits)==1
 p,t=hits[0];(a,b),c=t;assert all(e.s.boundary(x)==(0,0,False)for x in(a,b,c))
 new=replace(old,p,(a,(b,c)));rows=e.s.sites(new);oldrows=e.s.sites(old)
 assert e.flat(new)==e.flat(old);assert e.s.graph_intervals(rows)==e.s.graph_intervals(oldrows)==e.s.graph_arithmetic(rows)[0]
 data=e.s.compact(rows);dest=O/(name+'-readers-only-local.sites.json');dest.write_bytes(data)
 r={'name':name,'source':str(dest),'source_sha256':hashlib.sha256(data).hexdigest(),'one_closed_rotation':{'path':p,'span':[71,99],'direction':'right'},'before':e.s.metrics(old),'metrics':e.s.metrics(new),'word_and_both_CFGs_unchanged':True,'CI1_tail_bad':[i for i,(p,op,a)in enumerate(rows)if op=='CI'and a==1 and p.endswith('000000')],'bad_zero_paths':[{'site':i,'path':p}for i,(p,op,a)in enumerate(rows)if max(map(len,p.split('1')))>6]}
 result.append(r);print(json.dumps(r),flush=True)
(O/'one-local-rotation.json').write_text(json.dumps(result,indent=2)+'\n')
