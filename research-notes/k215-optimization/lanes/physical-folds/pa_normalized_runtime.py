"""Exact symbolic-segment executor matching pinned M6.Runtime.sstep.
No concrete sampling of file values/gap length. Python is an untrusted research checker.
The imported Lean theorem supports this execution model, not this new emitted artifact.
"""
from pathlib import Path
from collections import Counter
import json, hashlib, time
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'formula-encoding/pa196-backend'))
import baseline as b
BIT=lambda x:('b',x)
RUN=lambda x,a,c:('r',x,a,c)
BOX=lambda x:('x',x)
NONE=('plain',('none',))
physical=[6,2,0,4,3,7,8,5,1]
sk=[51,36,25,48,32,33,22,55,60]
def norm(xs):
 out=[]
 for x in xs:
  if x[0]=='b':x=RUN(x[1],0,1)
  if x[0]=='r' and x[2:]==(0,0):continue
  if out and x[0]=='r' and out[-1][0]=='r' and x[1]==out[-1][1]:
   y=out.pop();out.append(RUN(x[1],x[2]+y[2],x[3]+y[3]))
  else:out.append(x)
 return tuple(out)
def normL(xs):
 out=norm(xs)
 return out[:-1]if out and out[-1][0:2]==('r',0)else out
def oracle(q,br,x):
 if x==NONE and q in sk:
  r=sk.index(q);return (1 if r==0 else 3),('mark',r),False
 if x[0]=='mark':
  r=x[1]
  if r<9:
   if q==64:return 40,('plain',('inc',r)),False
   if q==0 and br is not None and r==br[0]:
    return (97,NONE,False)if br[1] else(40,('plain',('dec',r)),True)
 return None

def step(s,br,readrows):
 q,onl,L,R=s
 def read(bit):
  readrows.append((q,bit));return b.T.get((q,bit))
 def peel(x,tail,left):
  _,bit,a,c=x
  if c>0:
   z=(BIT(bit),RUN(bit,a,c-1))+tail
   return (q,left,z,R)if left else(q,left,L,z)
  if a==0:return(q,left,tail,R)if left else(q,left,L,tail)
  raise ValueError(('unpeelable',q,x))
 if onl:
  if not L:return(q,False,(),(BIT(0),)+R),False
  x,*tail=L;tail=tuple(tail)
  if x[0]=='b':return(q,False,tail,(x,)+R),False
  if x[0]=='r':
   row=read(x[1])
   if row and row[1]==-1 and row[2]==q:return(q,True,tail,(RUN(row[0],x[2],x[3]),)+R),False
   return peel(x,tail,True),False
  raise ValueError(('leftbox',s))
 if not R:raise ValueError(('emptyright',s))
 x,*tail=R;tail=tuple(tail)
 if x[0]=='b':
  row=read(x[1])
  if row is None:raise ValueError(('halt',q))
  w,d,q2=row
  return((q2,False,(BIT(w),)+L,tail)if d==1 else(q2,True,L,(BIT(w),)+tail)),True
 if x[0]=='r':
  row=read(x[1])
  if row and row[1]==1 and row[2]==q:return(q,False,(RUN(row[0],x[2],x[3]),)+L,tail),False
  return peel(x,tail,False),False
 if tail:raise ValueError(('nonfinalbox',s))
 o=oracle(q,br,x[1])
 if o:
  q2,x2,extra=o;return(q2,True,((BIT(1),)+L if extra else L),(BOX(x2),)),False
 row=read(0)
 if row and row[:2]==(0,-1):return(row[2],True,L,R),True
 raise ValueError(('boxblocked',s,br))

def decode_prefix(state,path,parent):
 q,onl,L,R=state
 if q!=84 or onl or normL(L)!=normL((BIT(1),)):return None
 original_L=L; original_R=R
 for bit in path[:-1]:
  while R and R[0][0]=='r' and R[0][2:]==(0,0):R=R[1:]
  if not R:return None
  x,*tail=R;tail=tuple(tail);v=int(bit)
  if x[0]=='b' and x[1]==v:R=tail
  elif x[0]=='r' and x[1]==v and x[3]>0:R=(RUN(v,x[2],x[3]-1),)+tail
  else:return None
  L=(BIT(v),)+L
 if not R:return None
 if not (R[0][0]=='b' and R[0][1]==int(path[-1]) or R[0][0]=='r' and R[0][1]==int(path[-1]) and R[0][3]>0):return None
 # decoder_map independently establishes each original internal transition
 # restores all prefix bits and does not inspect the arbitrary continuation.
 return parent,False,L,R

def run(path,q,br,targets,halt=False,limit=20000,entry_action=None):
 # Begin immediately before the source leaf's terminal bit; the decoder mapping
 # separately establishes this configuration with the prefix restored.
 L=tuple(BIT(int(x))for x in reversed('1'+path[:-1]))
 R=(BIT(int(path[-1])),RUN(0,1,48-len(path)),BIT(1),BOX(NONE))
 state=(q,False,L,R);moved=False;rows=[];entries={0};decodes=0;parent=q;pending_entry=True
 for tick in range(limit):
  if moved and (halt and state[0]==254 or state[0]==84 and not state[1] and normL(state[2])==normL((BIT(1),)) and norm(state[3]) in targets):return state,rows,tick,entries,decodes
  if moved:
   d=decode_prefix(state,path,parent)
   if d is not None:
    state=d;entries.add(len(rows));decodes+=1;pending_entry=True
  if pending_entry:
   entries.add(len(rows))
   key=(state[0],int(path[-1]));oldrow=b.T[key]
   if entry_action is not None:b.T[key]=entry_action
   try:state,m=step(state,br,rows)
   finally:b.T[key]=oldrow
   if m:pending_entry=False
  else:state,m=step(state,br,rows)
  moved|=m
 raise ValueError(('fuel',q,path))
def main():
 guards=json.loads((Path(__file__).parent/'pa196-all-leaf-guards.json').read_text())['records']
 norms={(r['state'],r['read'],tuple(r['opcode'])):tuple(r['canonical_action'])for r in guards if r['sufficient_suffixes'] and not r['uncovered_source_prefixes']}

 started=time.monotonic();groups,paths=b.b.decoder_map(b.T,b.tree)
 parent={p:q for q,ps in paths.items()for p in ps}
 cfg=b.s.graph_intervals(b.rows);foot=Counter();entry=Counter();fail=[];stats=[];examples={};decode_total=0
 for i,(path,op,arg)in enumerate(b.rows):
  q=parent[path[:-1]]
  for branch in ([True,False]if op=='CD' else[None]):
   br=(physical[arg],branch)if branch is not None else None
   try:
    expecteff=('inc',physical[arg])if op=='CI' else('dec',physical[arg])if op=='CD'and branch is False else('none',)
    targets=[]
    if op!='CH':
     k=cfg[i][1][0 if branch is not False else 1];dest=b.rows[k][0]
     targets=[norm(tuple(BIT(int(x))for x in dest)+(RUN(0,1,48+extra-len(dest)),BIT(1),BOX(('plain',expecteff))))for extra in range(5)]
    state,used,ticks,entries,decodes=run(path,q,br,targets,op=='CH',entry_action=norms.get((q,int(path[-1]),(op,arg))))
    if op=='CH':assert state[0]==254
    else:
     k=cfg[i][1][0 if branch is not False else 1];dest=b.rows[k][0]
     assert normL(state[2])==normL((BIT(1),)),('left',i,state)
     successes=[]
     for extra in range(5):
      want=tuple(BIT(int(x))for x in dest)+(RUN(0,1,48+extra-len(dest)),BIT(1),BOX(('plain',expecteff)))
      if norm(state[3])==norm(want):successes.append(extra)
     assert successes,('right',i,op,arg,branch,state,dest)
    decode_total+=decodes
    for k in entries:entry[used[k]]+=1
    for row in set(row for k,row in enumerate(used)if k not in entries):foot[row]+=1;examples.setdefault(row,[i,branch,ticks])
    stats.append(ticks)
   except Exception as ex:
    fail.append({'site':i,'path':path,'opcode':[op,arg],'branch':branch,'error':repr(ex)})
    if len(fail)>10:break
  if len(fail)>10:break
 box=json.loads((b.HERE/'native-box-protected-rows.json').read_text())
 boxset={(r['q'],r['read'])for r in box['rows']}
 allrows=set(foot)|boxset
 def export(rs):return[{'q':q,'read':x,'write':b.T[q,x][0],'direction':b.T[q,x][1],'target':b.T[q,x][2]}for q,x in sorted(rs)]
 result={'pin':box['pin'],'entry_normalizations':len(norms),'scope':'Own experimental normalized-entry footprint. Proven local convergence witnesses consumed; exact symbolic executor translation; all finite source sites, both decrement branches; arbitrary gap n and full file represented symbolically. Not a new Lean certificate. Footprint excludes every terminal-bit entry row and repeated decoding of the SAME source path. Each decoder interval is justified by the separately checked prefix-restoration decoder map, with arbitrary continuation. Leaf entries are separately governed by leaf-action allocation and contextual guards.','source_sha256':hashlib.sha256(b.s.compact(b.rows)).hexdigest(),'cases_checked':len(stats),'failures':fail,'max_steps':max(stats,default=0),'seconds':time.monotonic()-started,'protected_row_count':len(allrows),'postentry_row_count':len(foot),'decoder_intervals_excluded':decode_total,'protected_rows':export(allrows),'postentry_rows':export(foot),'examples':{str(k):v for k,v in examples.items()},'entry_rows':export(entry)}
 (Path(__file__).parent/'pa196-normalized-runtime-rows.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items()if k not in('protected_rows','postentry_rows','examples','entry_rows')},indent=2))
if __name__=='__main__':main()
