"""Global Cantor orientation change, with bounded macro arithmetic checks only."""
from pathlib import Path
import sys,json,hashlib,itertools
HERE=Path(__file__).parent;sys.path.insert(0,str(HERE.parent/'pa196-backend'))
import baseline as e
paircore=e.mac['I'][1][0];decodecore=e.mac['I'][0][0]
pw=e.flat(paircore);uw=e.flat(decodecore)
def intervals(tree):
 word=e.flat(tree);out=[]
 for i in range(len(word)):
  if word[i:i+len(pw)]==pw:out.append((i,i+len(pw),{1:6,6:1},'pair'))
  if i+len(uw)<=len(word)and word[i][0]=='CD'and word[i][1]not in(6,7)and word[i+1:i+len(uw)]==uw[1:]:out.append((i,i+len(uw),{6:7,7:6},'decode'))
 out.sort();assert all(x[1]<=y[0]for x,y in zip(out,out[1:]));return out

def transform(tree):
 edits=intervals(tree)
 def rename(q,mp):
  if e.s.leaf(q):return(q[0],mp.get(q[1],q[1]))if q[0]in('CI','CD')else q
  return rename(q[0],mp),rename(q[1],mp)
 def go(q,at=0):
  end=at+len(e.flat(q))
  for lo,hi,mp,_ in edits:
   if lo<=at and end<=hi:return rename(q,mp)
  if not any(at<hi and lo<end for lo,hi,_,_ in edits):return q
  return go(q[0],at),go(q[1],at+len(e.flat(q[0])))
 return go(tree),edits

def local_cfg(tree):
 rows=e.s.sites(tree);spans={}
 def visit(q,path='',at=0):
  end=at+len(e.flat(q));spans[path]=(at,end)
  if not e.s.leaf(q):visit(q[0],path+'0',at);visit(q[1],path+'1',at+len(e.flat(q[0])))
 visit(tree)
 def unwind(path,edge,n):
  while path:
   bit,path=path[-1],path[:-1]
   if bit==edge:
    n-=1
    if not n:
     k=spans[path][1]if edge=='0'else spans[path][0]
     return k if k<len(rows)else None
  return None
 out=[]
 for i,(path,op,arg)in enumerate(rows):
  nxt=i+1 if i+1<len(rows)else None
  ds=[nxt]if op=='CI'else[unwind(path,'0',1),nxt]if op=='CD'else[unwind(path,'0',arg)]if op=='CB'else[unwind(path,'1',arg)]if op=='CC'else[]
  out.append((op,arg,ds))
 return out

def run(cfg,regs,fuel=2000000):
 r=list(regs);pc=0
 for steps in range(fuel):
  if pc is None:return r,steps
  op,a,ds=cfg[pc]
  if op=='CI':r[a]+=1;pc=ds[0]
  elif op=='CD':
   nz=r[a]>0
   if nz:r[a]-=1
   pc=ds[int(nz)]
  elif op in('CB','CC'):pc=ds[0]
  else:raise ValueError('halt')
 raise ValueError('fuel')
def cantor(a,b):return(a+b)*(a+b+1)//2+b

def main():
 base=HERE.parent/'pa196-backend/pa-round2-0-0-h5swap.json';old=e.s.tree(json.loads(base.read_text()));new,edits=transform(old)
 ro=e.s.sites(old);rn=e.s.sites(new);go=e.s.graph_intervals(ro);gn=e.s.graph_intervals(rn)
 assert [p for p,_,_ in ro]==[p for p,_,_ in rn]
 assert all(a[1]==b[1]for a,b in zip(go,gn))
 results=[]
 for name in ['Z','a','b','c','I']:
  t,ee=transform(e.mac[name]);cfg=local_cfg(t);count=0;maximum=0
  for left,right,tail in itertools.product(range(5),repeat=3):
   regs=[11,right,cantor(tail,left),13,17,19,0,0,23]
   if name!='I':regs[2]=tail
   got,steps=run(cfg,regs);maximum=max(maximum,steps);want=list(regs)
   if name=='I':want[1]=4*cantor(right,left);want[2]=tail
   else:
    want[2]=cantor(regs[2],regs[1]);want[1]=0 if name=='Z'else regs[{'a':5,'b':4,'c':3}[name]]
   assert got==want,(name,left,right,tail,got,want)
   count+=1
  results.append({'macro':name,'samples':count,'max_steps':maximum,'rewritten_pair_cores':sum(x[3]=='pair'for x in ee),'rewritten_decode_cores':sum(x[3]=='decode'for x in ee)})
 raw=e.s.compact(rn);(HERE/'global-pair-reversed-source.json').write_bytes(raw)
 r={'pin':'407cdc356f6b586635e71ac92be394255f4bfea4','base_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(raw).hexdigest(),'old_metrics':e.s.metrics(old),'new_metrics':e.s.metrics(new),'pair_core_replacements':sum(x[3]=='pair'for x in edits),'decode_core_replacements':sum(x[3]=='decode'for x in edits),'macro_checks':results,'scope':'Structural global change pairNew(a,b)=pairOld(b,a), including formula constructors, stacks and command fields. Macro tests are bounded, not unbounded proofs. All scalar primitive positions/control destinations retained. Every affected command still needs a complete arithmetic contract and calibration. No literal machine or state-count claim.'}
 (HERE/'result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
if __name__=='__main__':main()
