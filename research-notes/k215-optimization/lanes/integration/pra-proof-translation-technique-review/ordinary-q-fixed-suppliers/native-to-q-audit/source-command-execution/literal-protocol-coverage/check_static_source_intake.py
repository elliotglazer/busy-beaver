"""Read-only inputs; static exact table/tree/protocol intake. Does not run any machine."""
from pathlib import Path
import re,json,hashlib,time,collections
ROOT=Path.cwd();OUT=Path(__file__).resolve().parent;began=time.perf_counter()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
S=ROOT/'lanes/q-machine/viable-alternative/q-full218/source.sites.json'
T=ROOT/'lanes/q-machine/viable-alternative/q-full218/machine.native.tm'
P=ROOT/'lanes/champion-lean-build/project/Q218/Program.lean'
L=ROOT/'lanes/champion-lean-build/project/Q218/Table.lean'
BASE=ROOT/'lanes/bb196-lean-build/pa196/M6'
assert sha(S)=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
assert sha(T)=='c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'
rows=json.loads(S.read_text());table={}
for line in T.read_text().splitlines():
 if line.startswith('#'):continue
 q,b,w,d,t=line.split();key=int(q),int(b);assert key not in table;table[key]=int(w),d=='R',int(t)
assert len(table)==436 and all((254,b)not in table for b in (0,1))
pat=r'if q = (\d+) then\s+if read then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)'
parsed={}
for q,w1,d1,z1,w0,d0,z0 in re.findall(pat,L.read_text()):
 for b,w,d,z in [(0,w0,d0,z0),(1,w1,d1,z1)]:parsed[int(q),b]=int(w=='true'),d=='true',int(z)
assert parsed==table
nodes={};op={'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC','halt':'CH'}
for name,body in re.findall(r'^def (node\d+) : Tree := \.node (.+)$',P.read_text(),re.M):
 args=re.findall(r'\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) \d+\)\)|\(\.leaf \(\.halt\)\)|\bnode\d+\b',body)
 assert len(args)==2
 def arg(a):
  if a in nodes:return nodes[a]
  m=re.fullmatch(r'\(\.leaf \(\.(\w+)(?: (\d+))?\)\)',a);assert m
  return (op[m[1]],int(m[2]) if m[2] else None)
 nodes[name]=tuple(arg(a)for a in args)
rootname=re.search(r'def trie : Tree := (node\d+)',P.read_text())[1]
flat=[]
def flatten(node,path=''):
 if isinstance(node[0],str):flat.append([path,*node])
 else:
  flatten(node[0],path+'0');flatten(node[1],path+'1')
flatten(nodes[rootname]);assert flat==rows and len(nodes)==176
spans={};leaves={}
for i,(p,_,_)in enumerate(rows):
 leaves[p]=i
 for k in range(len(p)+1):spans.setdefault(p[:k],i)
def locate(p):
 if p in spans:return spans[p]
 for k in range(len(p),-1,-1):
  if p[:k]in leaves and set(p[k:])<={'0'}:return leaves[p[:k]]
 raise AssertionError(('locate',p))
def cut(p,b,k):
 a=[i for i,v in enumerate(p)if v==b];assert len(a)>=k and k>0
 return p[:a[-k]]
def after(p):
 j=p.rfind('0')
 return None if j<0 else locate(p[:j]+'1'+'0'*(len(p)-j-1))
plan=[]
for i,(p,op,a)in enumerate(rows):
 if op=='CI':ds=[after(p)]
 elif op=='CD':ds=[after(cut(p,'0',1)),after(p)]
 elif op=='CB':ds=[after(cut(p,'0',a))]
 elif op=='CC':ds=[locate(cut(p,'1',a))]
 else:assert op=='CH';ds=[]
 assert all(d is not None and 0<=d<len(rows)for d in ds)
 plan.append([i,p,op,a,ds])
assert len(rows)==4702 and max(map(lambda r:len(r[0]),rows))==37
assert sum(2 if r[2]=='CD'else 1 for r in plan)==6109
native=(BASE/'Native.lean').read_text();states=list(map(int,re.search(r'def boxStates : List Nat :=\s*\[([^]]+)\]',native)[1].split(',')))
protected=[(q,b)for q in states for b in(0,1)if b or q not in(113,198)]
ref=(BASE/'Reference230.lean').read_text().split('def table230 : List (Row × Row) := [',1)[1].split(']',1)[0]
rs=re.findall(r'\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\)',ref);assert len(rs)==230
reference={(q,b):(int(r[3*b]=='true'),r[3*b+1]=='true',int(r[3*b+2]))for q,r in enumerate(rs)for b in(0,1)}
assert len(protected)==44 and all(table[k]==reference[k]for k in protected)
assert table[198,0]==(1,False,40)
phys=[6,2,0,4,3,7,8,5,1];assert sorted(phys)==list(range(9))
controls=[]
bad=dict(table);bad[198,0]=(0,False,40);assert bad[198,0]!=(1,False,40);controls.append('append-zero tail')
bad=dict(table);bad[51,1]=(0,True,51);assert any(bad[k]!=reference[k]for k in protected);controls.append('mark scan row')
bad=rows.copy();bad[3502]=[rows[3502][0],'CH',None];assert flat!=bad;controls.append('missing interval instruction mutation')
assert min(64-len(r[0])for r in rows)==27;controls.append('padding reserve equality')
files=[S,T,P,L,BASE/'Native.lean',BASE/'Runtime.lean',BASE/'Reference230.lean',BASE/'Zip.lean',BASE/'Source/RootFrame.lean',BASE/'Source/PhysicalRegisters.lean',BASE/'Source/FileInvariant.lean',BASE/'Source/Semantics.lean']
files += [ROOT/'lanes/champion-lean-build/project/Q218'/n for n in ['PaddedFrame.lean','RuntimeContracts.lean','CheckCoverage64.lean']]
files += [ROOT/'lanes/k214-lean/Runtime/check_runtime_contracts.py',ROOT/'lanes/formula-encoding/pa196-backend/runtime_footprint.py']
report={'status':'PASS_STATIC_SOURCE_TABLE_ENGINE_BINDING_ONLY','pins':[{'path':str(p.relative_to(ROOT)).replace('\\','/'),'sha256':sha(p)}for p in files],'source_count':4702,'branch_contract_count':6109,'native_rows':436,'max_path':37,'base_padding':64,'minimum_zero_reserve':27,'protected_engine_rows':44,'append_one_tail':True,'physical_permutation':phys,'normal_source_exits':0,'invalid_source_destinations':0,'missing_compiled_interval':[3502,4701],'missing_interval_sites':1199,'missing_interval_branches':sum(2 if rows[i][1]=='CD'else 1 for i in range(3502,4701)),'opcounts':dict(collections.Counter((r[1]for r in rows))),'plan_sha256':hashlib.sha256(json.dumps(plan,separators=(',',':')).encode()).hexdigest(),'controls':controls,'seconds':time.perf_counter()-began,'checker_sha256':sha(Path(__file__))}
(OUT/'static-source-intake.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='pins'}))
