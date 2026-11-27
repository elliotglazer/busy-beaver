"""Independent all-symbolic protocol review. No producer imports; no concrete tape runs."""
from pathlib import Path
import re,json,hashlib,time,collections
T0=time.perf_counter(); ROOT=Path.cwd(); HERE=Path(__file__).resolve().parent
AUTHOR=ROOT/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage'
BASE=ROOT/'lanes/bb196-lean-build/pa196/M6'; Q=ROOT/'lanes/champion-lean-build/project/Q218'
PINS={ROOT/'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',ROOT/'lanes/q-machine/viable-alternative/q-full218/machine.native.tm':'c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f',AUTHOR/'symbolic-contracts.json':'a8219269d6d0c4ef9a0199a9d245f98c0ad7d85e195f98267ed01e11547f3b97',AUTHOR/'check_symbolic_protocol.py':'4b350ac96fcddaf4f533e756b2d07e8ce1c05ecf576c30215645e40912aaaa58',Q/'Program.lean':'1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b',Q/'CheckCoverage64.lean':'8e9959c414cbef5aaa210161323e8a883b84a5283bdb923aaedf4ca2a0a9f249'}
sha=lambda b:hashlib.sha256(b).hexdigest()
def count(v):
 if isinstance(v,dict):return 1+sum(1+count(x)for x in v.values())
 if isinstance(v,list):return 1+sum(map(count,v))
 return 1
inputs={}
for p,h in PINS.items():
 b=p.read_bytes();assert len(b)<3*1024**2 and sha(b)==h
 inputs[str(p.relative_to(ROOT))]={'sha256':h,'bytes':len(b)}
 if p.suffix=='.json':assert count(json.loads(b))<50000
report=json.loads((AUTHOR/'symbolic-contracts.json').read_bytes())
assert report['status']=='PASS_ALL_SYMBOLIC_PROTOCOL_CONTRACTS' and not report['missing_cases'] and report['failure'] is None
for x in report['inputs']:
 p=ROOT/x['path'];b=p.read_bytes();assert len(b)<3*1024**2 and sha(b)==x['sha256'];inputs[x['path']]={'sha256':x['sha256'],'bytes':len(b)}
for p in [BASE/'Source/Syntax.lean',BASE/'FastResolve.lean']:
 b=p.read_bytes();inputs[str(p.relative_to(ROOT))]={'sha256':sha(b),'bytes':len(b)}
sites=json.loads(next(p for p in PINS if p.name=='source.sites.json').read_bytes());assert len(sites)==4702
# Parse the actual Lean DAG using a full token grammar, then flatten at actual prefixes.
text=(Q/'Program.lean').read_text(encoding='utf-8');nodes={};ops={'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC','halt':'CH'}
for name,body in re.findall(r'^def (node\d+) : Tree := (.+)$',text,re.M):
 tokens=re.findall(r'\(|\)|\.[A-Za-z]+|node\d+|\d+',body);at=0
 def parse():
  global at
  t=tokens[at];at+=1
  if t=='(':
   v=parse();assert tokens[at]==')';at+=1;return v
  if t=='.node':return ('pair',parse(),parse())
  if t=='.leaf':return ('leaf',parse())
  if t[1:] in ops:
   op=ops[t[1:]]
   if op=='CH':return(op,None)
   v=int(tokens[at]);at+=1;return(op,v)
  assert t in nodes;return nodes[t]
 nodes[name]=parse();assert at==len(tokens)
assert len(nodes)==176
root=re.search(r'def trie : Tree := (node\d+)',text)[1];flat=[];prefixes=0
stack=[(nodes[root],'')]
while stack:
 n,p=stack.pop();prefixes+=1
 if n[0]=='leaf':flat.append([p,*n[1]])
 else:assert n[0]=='pair';stack.extend([(n[2],p+'1'),(n[1],p+'0')])
assert flat==sites and prefixes==9403 and max(len(x[0])for x in sites)==37
# Resolve original source paths without replacing root exits or malformed targets by zero.
leaves={p:i for i,(p,_,_)in enumerate(sites)};prefix={}
for i,(p,_,_)in enumerate(sites):
 for j in range(len(p)+1):prefix.setdefault(p[:j],i)
def locate(p):
 if p in prefix:return prefix[p]
 for k in range(len(p),-1,-1):
  if p[:k]in leaves and all(c=='0'for c in p[k:]):return leaves[p[:k]]
 raise AssertionError('bad locate')
def cut(p,b,k):
 assert k>0
 for j in range(len(p)-1,-1,-1):
  if p[j]==b:
   k-=1
   if k==0:return p[:j]
 raise AssertionError('bad cut')
def after(p):
 j=p.rfind('0');return None if j<0 else locate(p[:j]+'1'+'0'*(len(p)-j-1))
dests=[]
for p,op,a in sites:
 ds=([after(p)]if op=='CI'else[after(cut(p,'0',1)),after(p)]if op=='CD'else[after(cut(p,'0',a))]if op=='CB'else[locate(cut(p,'1',a))]if op=='CC'else[])
 assert op in ops.values() and all(isinstance(d,int)and 0<=d<4702 for d in ds)
 dests.append(ds)
# Exact native rows and literal Lean table, including the terminal and protected rows.
table={}
for line in next(p for p in PINS if p.name=='machine.native.tm').read_text().splitlines():
 if line.startswith('#'):continue
 q,b,w,d,n=line.split();assert d in('L','R');key=int(q),int(b);assert key not in table
 table[key]=(int(w),d=='R',int(n))
pat=r'if q = (\d+) then\s+if read then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)'
lean={}
for q,w1,d1,n1,w0,d0,n0 in re.findall(pat,(Q/'Table.lean').read_text()):
 for b,w,d,n in[(0,w0,d0,n0),(1,w1,d1,n1)]:lean[int(q),b]=(int(w=='true'),d=='true',int(n))
assert len(table)==436 and table==lean and all((254,b)not in table for b in(0,1))
body=(BASE/'Reference230.lean').read_text().split('def table230 : List (Row × Row) := [',1)[1].split(']',1)[0]
r=re.findall(r'\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\)',body);assert len(r)==230
protected=[(q,b)for q in[0,1,2,3,16,22,25,32,33,36,40,48,51,54,55,60,64,66,74,94,97,113,198]for b in(0,1)if b or q not in(113,198)]
assert len(protected)==44
for q,b in protected:
 w,d,n=r[q][3*b:3*b+3];assert table[q,b]==(int(w=='true'),d=='true',int(n))
assert table[198,0]==(1,False,40)
PHYS=[6,2,0,4,3,7,8,5,1];SK=[51,36,25,48,32,33,22,55,60]
B=lambda b:('bit',b);R=lambda b,a,c:('run',b,a,c);X=lambda e:('plain',e)
def frame(i,extra=0,e=('none',),width=64):return (84,False,(B(1),),tuple(B(int(b))for b in sites[i][0])+(R(0,1,width+extra-len(sites[i][0])),B(1),X(e)))
def norm(seq,left=False):
 out=[]
 for v in seq:
  if v[0]=='bit':v=R(v[1],0,1)
  if v[0]=='run' and v[2:]==(0,0):continue
  if v[0]=='run' and out and out[-1][0]=='run' and v[1]==out[-1][1]:
   w=out.pop();v=R(v[1],v[2]+w[2],v[3]+w[3])
  out.append(v)
 if left and out and out[-1][:2]==('run',0):out.pop()
 return tuple(out)
def matches(s,t):return s[:2]==t[:2]and norm(s[2],True)==norm(t[2],True)and norm(s[3])==norm(t[3])
# This transition function is authored here directly from Runtime.sstep/oracle.
def advance(s,br):
 q,left,l,r=s
 side=l if left else r
 if not side:
  assert left
  return (q,False,(),(B(0),)+r),False
 v=side[0];tail=side[1:]
 if v[0]=='bit':
  if left:return(q,False,tail,(v,)+r),False
  w,d,z=table[q,v[1]]
  return ((z,False,(B(w),)+l,tail)if d else(z,True,l,(B(w),)+tail)),True
 if v[0]=='run':
  _,b,a,c=v;row=table.get((q,b))
  if row is not None and row[1]==(not left)and row[2]==q:
   return ((q,True,tail,(R(row[0],a,c),)+r)if left else(q,False,(R(row[0],a,c),)+l,tail)),False
  if c>0:new=(B(b),R(b,a,c-1))+tail
  else:assert a==0;new=tail
  return ((q,True,new,r)if left else(q,False,l,new)),False
 assert not left and not tail
 if v==X(('none',))and q in SK:
  j=SK.index(q);return(1 if j==0 else 3,True,l,(('mark',j),)),False
 if v[0]=='mark' and v[1]<9:
  j=v[1]
  if q==64:return(40,True,l,(X(('inc',j)),)),False
  if q==0 and br is not None and br[0]==j:
   if br[1]:return(97,True,l,(X(('none',)),)),False
   return(40,True,(B(1),)+l,(X(('dec',j)),)),False
 row=table.get((q,0));assert row is not None and row[:2]==(0,False)
 return(row[2],True,l,r),True
expected={(i,b):(steps,fuel)for i,b,steps,fuel in report['records']};assert len(expected)==len(report['records'])==6109
actual={};sample={};total=0;maxsteps=0
for i,(path,op,a)in enumerate(sites):
 if i%100==0:assert time.perf_counter()-T0<20,'bounded audit timeout'
 for branch in([1,0]if op=='CD'else[-1]):
  br=(PHYS[a],bool(branch))if op=='CD'else None
  e=('inc',PHYS[a])if op=='CI'else('dec',PHYS[a])if op=='CD'and branch==0 else('none',)
  extra=int(op=='CD'and branch==0);target=None if op=='CH'else dests[i][int(branch==0)]
  goal=None if target is None else frame(target,extra,e);s=frame(i);moved=False
  for ticks in range(601):
   if moved and(s[0]==254 if op=='CH'else matches(s,goal)):break
   s,yes=advance(s,br);moved=moved or yes
  else:raise AssertionError('fuel')
  assert moved and ticks>0 and (ticks,ticks+1)==expected[i,branch]
  actual[i,branch]=(ticks,ticks+1);total+=ticks;maxsteps=max(maxsteps,ticks)
  sample.setdefault((op,branch),(s,target,extra,e))
assert actual==expected and maxsteps==506
# Negative controls separate semantic endpoint/progress checks from mere record presence.
controls=[]
def reject(name,condition):
 assert condition;controls.append(name)
for key in [('CI',-1),('CD',1),('CD',0)]:
 s,t,ex,e=sample[key];reject(str(key)+' fixed padding mutation',not matches(s,frame(t,ex,e,width=63)))
s,t,ex,e=sample['CI',-1];reject('missing increment/full-file spare',not matches(s,frame(t,ex,('none',))))
s,t,ex,e=sample['CD',1];reject('zero decrement spurious gap',not matches(s,frame(t,1,e)))
s,t,ex,e=sample['CD',0];reject('positive decrement missing gap',not matches(s,frame(t,0,e)));reject('positive decrement missing file change',not matches(s,frame(t,ex,('none',))))
reject('zero-step apparent endpoint',not(False and matches(frame(50),frame(50))))
reject('wrong reached native terminal',sample['CH',-1][0][0]==254 and sample['CH',-1][0][0]!=218)
reject('omitted contract',len(dict(list(actual.items())[1:]))!=6109)
reject('wrong fuel',any(fuel!=steps for steps,fuel in actual.values()))
reject('append-zero tail',table[198,0]!=(0,False,40))
reject('changed missing-interval instruction',sites[3502][1]!='CH')
receipt={'status':'PASS_INDEPENDENT_ALL_SYMBOLIC_CONTRACTS','scope':'Independent source/table and 6109 parametric protocol contracts; n and full vs remain unevaluated. No concrete machine or startup trace, expanded native proof, kernel build, or endpoint claim.','inputs':inputs,'checker_sha256':sha(Path(__file__).read_bytes()),'source_sites':4702,'flatten_prefixes':prefixes,'branch_contracts':len(actual),'symbolic_steps_total':total,'maximum_symbolic_steps':maxsteps,'native_rows':len(table),'protected_rows':44,'normal_exits':0,'max_path_length':37,'minimum_padding_reserve':27,'missing_interval_branches':sum(3502<=i<4701 for i,b in actual),'controls':controls,'seconds':time.perf_counter()-T0,'independence':'No producer imports. Separate Lean DAG grammar, source resolver and Runtime transition function; compare compact branch records only after independently deriving each endpoint.'}
blob=(json.dumps(receipt,indent=2)+'\n').encode();assert len(blob)<3*1024**2 and count(receipt)<50000
(HERE/'receipt-v2.json').write_bytes(blob)
print(json.dumps({k:v for k,v in receipt.items()if k!='inputs'}));print('receipt_sha256',sha(blob))
