"""Finite binding of PRA243 literal rows to the paper's all-file decoder and register contracts.

Run python -B literal_check.py. The only inputs are files under native/.
Box steps are the separately proved unary-file lemmas in FLAT-TIME.md.
"""
from pathlib import Path
import hashlib, json
from functools import lru_cache
here=Path(__file__).resolve().parent
base=here.parent/'pra243'/'native'
rows=json.loads((base/'source.sites.json').read_text())
def parse(lines):
 out={}
 for line in lines:
  if not line.strip() or line.startswith('#!'):continue
  q,b,w,d,t=line.split();q,b,w,t=map(int,(q,b,w,t))
  assert b in (0,1) and w in (0,1) and d in ('L','R') and (q,b) not in out
  out[q,b]=(w,1 if d=='R' else -1,t)
 return out
reference=parse((base/'machine.native.tm').read_text().splitlines())
table=parse((here/'edited-native.tm').read_text().splitlines())
edit={(519,0):(0,-1,603),(1307,0):(0,-1,603),(577,0):(0,-1,554),(577,1):(1,-1,572),(578,0):(0,-1,554),(578,1):(1,-1,572)}
assert table==reference|edit and len([k for k in reference if reference[k]!=table[k]])==6
dense=parse((here/'machine.tm').read_text().splitlines())
labels={q for q,b in table}
assert len(labels)==243 and 254 not in labels
assert set(table)=={(q,b) for q in labels for b in (0,1)}
assert set(dense)=={(q,b) for q in range(241) for b in (0,1)}
# Propagate a simulation map from the two literal tables without trusting the optimizer's map.
mapping={74:0,254:241};todo=[74]
for native in todo:
 for b in (0,1):
  w,d,t=table[native,b]
  dw,dd,dt=dense[mapping[native],b]
  assert (dw,dd)==(w,d)
  if t in mapping:assert mapping[t]==dt
  else:
   assert dt!=241;mapping[t]=dt;todo.append(t)
assert set(mapping)==labels|{254} and set(mapping.values())==set(range(242))
assert all((q==254)==(v==241)for q,v in mapping.items())
protected=parse("""0 0 1 R 94
0 1 1 R 0
1 0 0 L 1
1 1 1 L 2
2 0 0 L 3
2 1 1 L 2
3 0 0 L 5
3 1 1 L 2
16 0 1 L 1
16 1 0 L 1
22 0 0 R 33
22 1 1 R 22
25 0 0 R 36
25 1 1 R 25
32 0 0 R 48
32 1 1 R 32
33 0 0 R 32
33 1 1 R 33
36 0 0 R 51
36 1 1 R 36
40 0 0 L 4
40 1 1 L 54
48 0 0 R 25
48 1 1 R 48
51 0 0 R 16
51 1 1 R 51
54 0 0 L 40
54 1 1 L 54
55 0 0 R 22
55 1 1 R 55
60 0 0 R 55
60 1 1 R 60
64 0 0 R 74
64 1 1 R 64
66 0 1 R 198
66 1 1 L 54
74 0 1 R 0
74 1 1 R 64
94 0 0 R 66
94 1 0 R 0
97 0 1 L 113
97 1 1 L 97
113 1 0 L 97
198 0 1 L 40
198 1 1 L 113""".splitlines())
assert len(protected)==45 and all(table[k]==v for k,v in protected.items())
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
  readrows.append((q,bit));return table.get((q,bit))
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


def cut(path,bit,k):
 if k==0:return path
 for j in range(len(path)-1,-1,-1):
  if path[j]==bit:
   k-=1
   if k==0:return path[:j]
 raise AssertionError('malformed selected-bit cut')
@lru_cache(None)
def locate(prefix):
 for i,(p,_,_)in enumerate(rows):
  if p.startswith(prefix) or(prefix.startswith(p) and all(b=='0'for b in prefix[len(p):])):return i
 raise AssertionError('unresolved path')
def after(path):
 a=list(path)
 for j in range(len(a)-1,-1,-1):
  if a[j]=='0':
   a[j]='1'
   return locate(''.join(a))
  a[j]='0'
 raise AssertionError('unexpected normal exit')
def frame(i,extra=0,effect=('none',),width=64):
 p=rows[i][0];assert len(p)<=width
 return(84,False,(('b',1),),tuple(('b',int(b))for b in p)+(('r',0,1,width+extra-len(p)),('b',1),('x',('plain',effect))))
def matches(s,t):
 return s[:2]==t[:2] and normL(s[2])==normL(t[2]) and norm(s[3])==norm(t[3])
def coeff(s,br):
 q,onl,l,r=s;v=[0]*13
 if onl and not l:return v
 x=(l if onl else r)[0]
 if x[0]=='b':
  v[1]=0 if onl else 1;return v
 if x[0]=='r':
  row=table.get((q,x[1]))
  if row and row[1]==(-1 if onl else 1)and row[2]==q:v[0],v[1]=x[2],x[3]
  return v
 assert not onl and len(r)==1
 box=x[1]
 if box==NONE and q in sk:
  j=sk.index(q);v[1]=4*j+3
  for k in range(j):v[4+k]=2
 elif box[0]=='mark'and q in(0,64):
  j=box[1];assert j<9
  if q==64:v[1:4]=[7,4,2]
  else:
   assert br and br[0]==j
   v[1]=4*j+(7 if br[1]else 4)
   for k in range(j):v[4+k]=2
 else:
  assert table[q,0][:2]==(0,-1);v[1]=1
 return v
expected={(i,b)for i,(_,op,_)in enumerate(rows)for b in([1,0]if op=='CD'else[-1])}
assert len(rows)==3954 and max(map(lambda z:len(z[0]),rows))==40

def span(state):
 return sum(x[2]+x[3] if x[0]=='r' else int(x[0]=='b') for x in state[2]+state[3])
samples={};kinds={};maxsteps=0;max_coeff=[0]*13;span_max=0;trace_hash=hashlib.sha256()
for i,b in sorted(expected):
 p,op,arg=rows[i];kinds[op]=kinds.get(op,0)+1
 br=None if b==-1 else(physical[arg],b==1)
 dest=-1 if op=='CH' else after(p)if op=='CI'or(op=='CD'and b==0)else after(cut(p,'0',1))if op=='CD'else after(cut(p,'0',arg))if op=='CB'else locate(cut(p,'1',arg))
 extra=int(op=='CD'and b==0)
 effect=('inc',physical[arg])if op=='CI'else('dec',physical[arg])if op=='CD'and b==0 else('none',)
 target=None if op=='CH'else frame(dest,extra,effect)
 s=frame(i);moved=False;D=[0]*13
 for ticks in range(800):
  span_max=max(span_max,span(s))
  if moved and (s[0]==254 if op=='CH' else s[:2]==(84,False) and matches(s,target)):break
  delta=coeff(s,br);D=[x+y for x,y in zip(D,delta)]
  s,m=step(s,br,[]);moved|=m
 else: raise AssertionError(('unmatched literal exit',i,b))
 assert D[1]>0 and min(D)>=0
 if op=='CH':assert ticks==3
 if i==50 or op=='CI' and 'inc' not in samples:samples[(i,b) if i==50 else 'inc']=(s,dest,extra,effect,D)
 maxsteps=max(maxsteps,ticks);max_coeff=list(map(max,zip(max_coeff,D)))
 trace_hash.update((json.dumps([i,b,dest,extra,ticks,D],separators=(',',':'))+'\n').encode())
assert len(expected)==5117 and maxsteps<800
neg=[]
s,d,e,eff,D=samples[50,1]
assert not matches(s,frame(d,width=48));neg.append('48-cell header rejected')
assert not matches(s,frame(d,1));neg.append('wrong zero-branch gap rejected')
assert not matches(s,frame(d,0,('inc',1)));neg.append('wrong zero-branch file effect rejected')
s,d,e,eff,D=samples[50,0]
assert not matches(s,frame(d,0,eff));neg.append('missing positive-branch gap rejected')
assert not matches(s,frame(d,e,('none',)));neg.append('missing decrement rejected')
s,d,e,eff,D=samples['inc']
assert not matches(s,frame(d,e,('none',)));neg.append('missing increment rejected')
assert samples[50,1][4]==[8,578,0,0,4,4,0,0,0,0,0,0,0]
assert samples[50,0][4]==[8,576,0,0,4,4]+[0]*7

# Independently replay the complete startup, not only its active registers.
bootpath=base/'startup.json'
boot=json.loads(bootpath.read_text())
vs=[0,0,0,0,0,0,4,0,0]+[1]*57
assert boot['complete_frame']['physical_file']==vs
assert rows[50]==['101010010000','CD',1]
assert physical==[6,2,0,4,3,7,8,5,1]
right=[int(b)for b in rows[50][0]]+[0]*(77-len(rows[50][0]))+[1]
for v in vs:right.extend([0]+[1]*(v+1))
expected_ones={-1}|{i for i,b in enumerate(right)if b}
assert len(expected_ones)==133
assert sorted(expected_ones)==boot['complete_frame']['relative_ones']

q,dq,h,ones,used=74,0,0,set(),set()
for t in range(128704):
 k=(q,int(h in ones));used.add(k)
 w,d,q=table[k]
 dw,dd,dq=dense[dq,k[1]]
 assert (dw,dd,dq)==(w,d,mapping[q])
 if w:ones.add(h)
 else:ones.discard(h)
 h+=d
assert q==84 and h==-2 and {x-h for x in ones}==expected_ones
assert sorted(used)==[tuple(k)for k in boot['used_rows']]
assert boot['steps']==128704 and boot['source_ordinal']==50 and boot['gap_marker']==77
assert samples[50,1][1:4]==(53,0,('none',))
assert samples[50,0][1:4]==(51,1,('dec',2))
report=dict(working_states=len(dense)//2,sparse_working=len(labels),rows=len(dense),source_sites=len(rows),cases=len(expected),
  opcode_cases=kinds,symbolic_steps_max=maxsteps,duration_coefficient_maxima=max_coeff,
  outside_span_majorant=span_max+10,transcript_sha256=trace_hash.hexdigest(),startup_steps=128704,frame_ones=len(expected_ones),
  protected_rows=len(protected),negative_controls=neg,full_dense_startup_steps_checked=128704,
  dense_sha256=hashlib.sha256((here/'machine.tm').read_bytes()).hexdigest())
(here/'receipt.json').write_bytes((json.dumps(report,indent=2)+'\n').encode())
print(json.dumps(report,indent=2))
