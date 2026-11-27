"""Bounded exact K214 symbolic contracts, with independent step/duration replay.
No concrete register/gap sampling. No Lean build or table/source edits.
"""
from pathlib import Path
import sys,json,re,hashlib,time,collections
ROOT=Path(__file__).resolve().parents[3]
OUT=Path(__file__).resolve().parent
SOURCE=ROOT/'lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
TABLE=ROOT/'lanes/emitter-sharing/unfold1305-214/candidate.native.tm'
B=lambda x:('b',int(x))
R=lambda x,a,c:('r',int(x),a,c)
X=lambda x:('x',x)
PLAIN=('plain',('none',))
PHYS=[6,2,0,4,3,7,8,5,1]
SK=[51,36,25,48,32,33,22,55,60]

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def frame(path,extra=0,effect=('none',)):
 return(84,False,(B(1),),tuple(B(x)for x in path)+(R(0,1,48+extra-len(path)),B(1),X(('plain',effect))))
def norm(xs):
 # Exact fold-right push from M6.Runtime, independent of the inherited fold-left port.
 result=()
 for x in reversed(xs):
  if x[0]=='b':x=R(x[1],0,1)
  if x[0]=='r'and x[2:]==(0,0):continue
  if x[0]=='r'and result and result[0][0]=='r'and x[1]==result[0][1]:
   y=result[0];result=(R(x[1],x[2]+y[2],x[3]+y[3]),)+result[1:]
  else:result=(x,)+result
 return result
def normleft(xs):
 result=norm(xs)
 return result[:-1]if result and result[-1][:2]==('r',0)else result
def match(s,t):return s[:2]==t[:2]and normleft(s[2])==normleft(t[2])and norm(s[3])==norm(t[3])
def duration(n=0,c=0,length=0,total=0,prefix=0):
 return(n,c,length,total)+tuple(2 if j<prefix else 0 for j in range(9))

def symbolic_step(table,branch,state):
 q,left,l,r=state
 zero=duration()
 if left:
  if not l:return(q,False,(),(B(0),)+r),False,zero,'view'
  x,*tail=l;tail=tuple(tail)
  if x[0]=='b':return(q,False,tail,(x,)+r),False,zero,'view'
  assert x[0]=='r','box on left is unsupported'
  _,b,a,c=x;row=table.get((q,b))
  if row is not None and row[1]is False and row[2]==q:
   return(q,True,tail,(R(row[0],a,c),)+r),False,duration(a,c),'scan'
  if c:return(q,True,(B(b),R(b,a,c-1))+tail,r),False,zero,'peel'
  assert a==0,'unpeelable unknown-length run'
  return(q,True,tail,r),False,zero,'peel'
 assert r,'empty right side is unsupported'
 x,*tail=r;tail=tuple(tail)
 if x[0]=='b':
  w,right,nq=table[q,x[1]]
  return((nq,False,(B(w),)+l,tail)if right else(nq,True,l,(B(w),)+tail)),True,duration(c=1),'step'
 if x[0]=='r':
  _,b,a,c=x;row=table.get((q,b))
  if row is not None and row[1]is True and row[2]==q:
   return(q,False,(R(row[0],a,c),)+l,tail),False,duration(a,c),'scan'
  if c:return(q,False,l,(B(b),R(b,a,c-1))+tail),False,zero,'peel'
  assert a==0,'unpeelable unknown-length run'
  return(q,False,l,tail),False,zero,'peel'
 assert not tail and x[0]=='x'
 box=x[1]
 if box==PLAIN and q in SK:
  index=SK.index(q)
  return(1 if index==0 else 3,True,l,(X(('mark',index)),)),False,duration(c=4*index+3,prefix=index),'mark'
 if box[0]=='mark'and box[1]<9:
  index=box[1]
  if q==64:
   return(40,True,l,(X(('plain',('inc',index))),)),False,duration(c=7,length=4,total=2),'inc'
  if q==0 and branch is not None and branch[0]==index:
   if branch[1]:
    return(97,True,l,(X(PLAIN),)),False,duration(c=4*index+7,prefix=index),'dec0'
   return(40,True,(B(1),)+l,(X(('plain',('dec',index))),)),False,duration(c=4*index+4,prefix=index),'decp'
 row=table.get((q,0));assert row is not None and row[:2]==(0,False),'blocked box'
 return(row[2],True,l,r),True,duration(c=1),'step'

def main():
 start=time.perf_counter()
 assert sha(SOURCE)=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
 assert sha(TABLE)=='a5bcfb8b3dd9462719840c494665213fcbf4f1393584e3ef3e605bb6c21f01bf'
 rows=json.loads(SOURCE.read_text()); table={}
 for line in TABLE.read_text().splitlines():
  if line.startswith('#!'):continue
  q,b,w,d,t=line.split();key=(int(q),int(b));assert key not in table
  table[key]=(int(w),d=='R',int(t))
 assert len(table)==428 and all((254,b)not in table for b in(0,1))
 reference=ROOT/'lanes/bb196-lean-build/pa196/M6/Reference230.lean'
 raw=reference.read_text();body=raw.split('def table230 : List (Row × Row) := [',1)[1].split(']',1)[0]
 rs=re.findall(r'\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\)',body)
 assert len(rs)==230
 ref={}
 for q,row in enumerate(rs):
  for b in(0,1):
   w,d,t=row[3*b:3*b+3];ref[q,b]=(int(w=='true'),d=='true',int(t))
 states=[0,1,2,3,16,22,25,32,33,36,40,48,51,54,55,60,64,66,74,94,97,113,198]
 protected=[(q,b)for q in states for b in(0,1)if not(q in(113,198)and b==0)]
 assert len(protected)==44 and all(table[k]==ref[k]for k in protected)
 assert table[198,0]==(1,False,40)
 # The literal Lean path resolver, with failure distinct from normal root exit.
 def locate(p):
  for i,(path,_,_)in enumerate(rows):
   if path.startswith(p)or(p.startswith(path)and set(p[len(path):])<={'0'}):return i
  raise AssertionError(('unresolved path',p))
 def successor(p):
  if not p or set(p)=={'1'}:return None
  k=p.rfind('0');return p[:k]+'1'+'0'*(len(p)-k-1)
 def after(p):
  q=successor(p);return None if q is None else locate(q)
 def cut(p,bit,k):
  at=[i for i,b in enumerate(p)if b==bit];assert len(at)>=k,('malformed cut',p,bit,k)
  return p[:at[-k]]
 resolved=[]
 for path,op,arg in rows:
  if op=='CI':dest=[after(path)]
  elif op=='CD':dest=[after(cut(path,'0',1)),after(path)]
  elif op=='CB':dest=[after(cut(path,'0',arg))]
  elif op=='CC':dest=[locate(cut(path,'1',arg))]
  else:assert op=='CH';dest=[]
  resolved.append(dest)
 # Compare against both inherited source graph constructions, not their table allocation.
 sys.path.insert(0,str(ROOT/'lanes/formula-encoding/pa196-backend'))
 import runtime_footprint as rt
 rt.b.T={k:(w,1 if d else -1,t)for k,(w,d,t)in table.items()}
 trie=rt.b.s.tree(rows);intervals=rt.b.s.graph_intervals(rows);arith,_=rt.b.s.graph_arithmetic(rows)
 assert intervals==arith
 assert all([0 if k is None else k for k in ds]==intervals[i][1]for i,ds in enumerate(resolved))
 assert len(rows)==4363 and max(len(p)for p,_,_ in rows)==37
 records=[];tags=collections.Counter();usedrows=set();maxsteps=0
 for i,(path,op,arg)in enumerate(rows):
  for branch in([True,False]if op=='CD'else[None]):
   br=(PHYS[arg],branch)if branch is not None else None
   effect=('inc',PHYS[arg])if op=='CI'else('dec',PHYS[arg])if op=='CD'and branch is False else('none',)
   target=None if op=='CH'else resolved[i][int(branch is False)]
   ordinal=-1 if op=='CH'else(0 if target is None else target)
   candidates=[]if op=='CH'else[frame(rows[ordinal][0],e,effect)for e in range(5)]
   s=frame(path);moved=False;D=[0]*13
   for ticks in range(3000):
    if moved:
     if op=='CH'and s[0]==254:extra=-1;break
     if op!='CH':
      matches=[e for e,t in enumerate(candidates)if match(s,t)]
      if matches:assert len(matches)==1;extra=matches[0];break
    # Replay against the old independent operational port, but NEVER decode_prefix/run.
    read=[];old,old_m=rt.step(s,br,read);usedrows.update(read)
    nxt,m,d,tag=symbolic_step(table,br,s)
    assert nxt==old and m==old_m,('step mismatch',i,ticks)
    D=[a+b for a,b in zip(D,d)];tags[tag]+=1;s=nxt;moved=moved or m
   else:raise AssertionError(('fuel',i,branch))
   assert D[1]>0,'strict physical progress must hold at n=0'
   records.append([i,-1 if branch is None else int(branch),ordinal,extra,ticks,ticks+1,D])
   maxsteps=max(maxsteps,ticks)
   assert time.perf_counter()-start<24,'24-second bounded check'
 assert len(records)==5672 and maxsteps==506
 input_paths=[SOURCE,TABLE,reference,ROOT/'lanes/bb196-lean-build/pa196/M6/Native.lean',ROOT/'lanes/bb196-lean-build/pa196/M6/Runtime.lean',ROOT/'lanes/bb196-lean-build/pa196/M6/Source/Syntax.lean',Path(rt.__file__),Path(rt.b.s.__file__)]
 result={'format':'k214-exact-runtime-contracts-v1','scope':'All-natural conventional source evidence, not a Lean kernel proof. Complete symbolic execution from root84; no decoder skipping or entry normalization.','pins':[{'path':str(p.relative_to(ROOT)).replace('\\','/'),'sha256':sha(p)}for p in input_paths],'source_count':len(rows),'case_count':len(records),'max_path_length':37,'box_rows_match':44,'append_one_tail_match':True,'all_resolveAt_cases_valid':True,'root_exit_destination_count':sum(k is None for ds in resolved for k in ds),'opcode_counts':dict(collections.Counter(op for _,op,_ in rows)),'duration_columns':['gap_n','constant','file_length','sum_all_registers']+[f'register_{i}'for i in range(9)],'record_columns':['site','zero_branch_minus1_for_none','target_ordinal_minus1_for_halt','extra_minus1_for_halt','symbolic_steps','Lean_exec_fuel','physical_duration_coefficients'],'records':records,'max_symbolic_steps':maxsteps,'symbolic_step_kinds':dict(tags),'used_literal_rows':len(usedrows),'seconds':time.perf_counter()-start,'producer_sha256':sha(Path(__file__))}
 encoded=(json.dumps(result,separators=(',',':'))+'\n').encode();assert len(encoded)<3*1024**2
 out=OUT/'runtime-contracts.json';out.write_bytes(encoded)
 print(json.dumps({k:v for k,v in result.items()if k not in('records','pins','scope','duration_columns','record_columns')},indent=2));print('artifact',len(encoded),sha(out))
if __name__=='__main__':main()
