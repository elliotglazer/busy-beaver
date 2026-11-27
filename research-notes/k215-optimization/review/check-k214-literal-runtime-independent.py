from pathlib import Path
import sys,json,re,hashlib,time,datetime,copy
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
start=time.perf_counter()
manifest=json.loads((R/'lanes/k214-lean/literal-runtime-source-comparison.json').read_text())
packet=json.loads((R/'lanes/k214-lean/Runtime/runtime-contracts.json').read_text())
checked={}
for item in manifest['pins']+packet['pins']:
 p=R/item['path'];assert sha(p)==item['sha256'],item['path'];checked[item['path']]=item['sha256']
rows=json.loads((R/'lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json').read_text())
table={}
for line in (R/'lanes/emitter-sharing/unfold1305-214/candidate.native.tm').read_text().splitlines():
 if line.startswith('#!'):continue
 q,b,w,d,t=line.split();assert (int(q),int(b))not in table
 table[int(q),int(b)]=(int(w),1 if d=='R'else-1,int(t))
assert len(table)==428 and all((254,b)not in table for b in (0,1))
assert all((84,b)in table for b in (0,1))
native=(R/'lanes/bb196-lean-build/pa196/M6/Native.lean').read_text(encoding='utf8')
states=list(map(int,re.search(r'def boxStates : List Nat :=\s*\[([^]]+)\]',native).group(1).split(',')))
protected=[(q,b)for q in states for b in(0,1)if b or q not in(113,198)]
reference=(R/'lanes/bb196-lean-build/pa196/M6/Reference230.lean').read_text(encoding='utf8')
body=reference.split('def table230 : List (Row × Row) := [',1)[1].split(']',1)[0]
rr=re.findall(r'\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\)',body)
ref={(q,b):(int(v[3*b]=='true'),1 if v[3*b+1]=='true'else-1,int(v[3*b+2]))for q,v in enumerate(rr)for b in(0,1)}
assert len(protected)==44 and all(table[k]==ref[k]for k in protected)
assert table[198,0]==(1,-1,40)
sys.path.insert(0,str(R/'lanes/formula-encoding/pa196-backend'))
import runtime_footprint as rt
rt.b.T=table
# Do not call rt.run, rt.decode_prefix, or the producer main.
def cut(path,bit,k):
 if k==0:return path
 for j in range(len(path)-1,-1,-1):
  if path[j]==bit:
   k-=1
   if k==0:return path[:j]
 raise AssertionError('malformed selected-bit cut')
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
def frame(i,extra=0,effect=('none',),width=48):
 p=rows[i][0];assert len(p)<=width
 return(84,False,(('b',1),),tuple(('b',int(b))for b in p)+(('r',0,1,width+extra-len(p)),('b',1),('x',('plain',effect))))
def matches(s,t):
 return s[:2]==t[:2] and rt.normL(s[2])==rt.normL(t[2]) and rt.norm(s[3])==rt.norm(t[3])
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
 if box==rt.NONE and q in rt.sk:
  j=rt.sk.index(q);v[1]=4*j+3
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
assert len(rows)==4363 and max(map(lambda z:len(z[0]),rows))==37
seen=set();samples={};kinds={};maxsteps=0
for record in packet['records']:
 i,b,dest,extra,ticks,fuel,claimed=record
 assert (i,b)in expected and(i,b)not in seen;seen.add((i,b))
 p,op,arg=rows[i];kinds[op]=kinds.get(op,0)+1
 br=None if b==-1 else(rt.physical[arg],b==1)
 if op=='CH':assert dest==-1 and extra==-1 and ticks==3
 else:
  target=after(p)if op=='CI'or(op=='CD'and b==0)else after(cut(p,'0',1))if op=='CD'else after(cut(p,'0',arg))if op=='CB'else locate(cut(p,'1',arg))
  assert dest==target
  assert extra==(1 if op=='CD'and b==0 else 0)
 effect=('inc',rt.physical[arg])if op=='CI'else('dec',rt.physical[arg])if op=='CD'and b==0 else('none',)
 s=frame(i);moved=False;D=[0]*13
 for t in range(ticks):
  delta=coeff(s,br);D=[x+y for x,y in zip(D,delta)]
  s,m=rt.step(s,br,[]);moved|=m
 assert moved and fuel==ticks+1 and D==claimed and D[1]>0 and all(x>=0 for x in D)
 if op=='CH':assert s[0]==254
 else:assert matches(s,frame(dest,extra,effect)),(i,b,s)
 if (i,b)in [(25,1),(25,0)]or op=='CI'and 'inc'not in samples:samples[(i,b) if op=='CD'else'inc']=(s,dest,extra,effect,D)
 maxsteps=max(maxsteps,ticks)
 assert time.perf_counter()-start<24,'bounded 24-second review'
assert seen==expected and len(seen)==5672 and maxsteps==506
neg=[]
s,d,e,eff,D=samples[25,1]
assert not matches(s,frame(d,width=38));neg.append('38-cell header rejected')
assert not matches(s,frame(d,1));neg.append('wrong zero-branch gap rejected')
assert not matches(s,frame(d,0,('inc',1)));neg.append('wrong zero-branch file effect rejected')
s,d,e,eff,D=samples[25,0]
assert not matches(s,frame(d,0,eff));neg.append('missing positive-branch gap rejected')
assert not matches(s,frame(d,e,('none',)));neg.append('missing decrement rejected')
s,d,e,eff,D=samples['inc']
assert not matches(s,frame(d,e,('none',)));neg.append('missing increment rejected')
assert samples[25,1][4]==[8,462,0,0,4,0,0,0,0,0,0,0,0]
assert samples[25,0][4]==[8,460,0,0,4]+[0]*8
result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS','scope':'Independent full-dispatch symbolic replay and exact source/branch/effect/endpoint check; not a Lean kernel proof','cases':len(seen),'sites':len(rows),'max_symbolic_steps':maxsteps,'opcode_cases':kinds,'protected_rows':len(protected),'negative_controls':neg,'seconds':time.perf_counter()-start,'pins':checked,'checker_sha256':sha(Path(__file__)),'notes':['All source successors resolve to actual valid sites; no restart fallback used.','Only rt.step and normalization used, never decode_prefix or run shortcuts.','Positive duration/moved witnesses hold for every case.','All records checked against exact fixed full-file effect and gap, rather than accepting any target gap.']}
out=R/'review/k214-literal-runtime-independent-check.json'
out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
print(json.dumps({k:v for k,v in result.items()if k not in('pins','notes')},indent=2))

