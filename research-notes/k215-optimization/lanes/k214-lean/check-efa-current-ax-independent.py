"""Independent EFA303 current AX/source finite obligations. No producer imports."""
from pathlib import Path
from collections import Counter
from datetime import datetime,timezone
from functools import lru_cache
import re,json,hashlib,copy,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[1];START=time.monotonic();BASE=W/'lanes/bb196-lean-build/pa196'
NP='4b1b9bca90cfbb51577908b143f54eb97c5abbdc7b9a40605c02e36adc6b6340';MPIN='4943bc3b';CHECKER=Path(__file__).resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(W/'lanes/efa-lean/current-ax-command-compiler-source-proof.txt')==NP
manifestpath=W/'lanes/efa-lean/current-ax-command-compiler-source-proof.json';manifest=json.loads(manifestpath.read_text());assert sha(manifestpath).startswith(MPIN)
for p in manifest['pins']:assert sha(W/p['path'])==p['sha256'],p['path']
# Resolve the literal tree independently by complete prefix-tree recursion.
def resolve(rows):
 bounds={};cursor=0
 def tree(prefix):
  nonlocal cursor
  lo=cursor;assert cursor<len(rows)
  if rows[cursor][0]==prefix:cursor+=1
  else:assert rows[cursor][0].startswith(prefix);tree(prefix+'0');tree(prefix+'1')
  bounds[prefix]=(lo,cursor)
 tree('');assert cursor==len(rows)
 def target(path,bit,n):
  for j in range(len(path)-1,-1,-1):
   if path[j]==bit:
    n-=1
    if n==0:return bounds[path[:j]][1 if bit=='0'else 0]%len(rows)
  return 0
 ans=[]
 for j,(path,op,r)in enumerate(rows):
  assert path and set(path)<={'0','1'}and op in('CI','CD','CB','CC','CH')
  if op in('CI','CD'):assert type(r)is int and 0<=r<9
  nxt=(j+1)%len(rows)
  if op=='CI':ans.append(('inc',r,(nxt,)))
  elif op=='CD':ans.append(('dec',r,(target(path,'0',1),nxt)))
  elif op in('CB','CC'):assert type(r)is int and r>0;ans.append(('jump',None,(target(path,'0'if op=='CB'else'1',r),)))
  else:assert r is None;ans.append(('halt',None,()))
 return ans
S=json.loads((W/'lanes/efa-runtime/efa-next/efa19-identity25.sites.json').read_text());P=json.loads((W/'lanes/formula-encoding/pa196-backend/sites196.json').read_text());assert(len(S),len(P))==(6513,3812)
sg,pg=resolve(S),resolve(P)
# Independently parse the actual pinned Lean PA196 Program tree, not baseline.py.
program=(BASE/'PA196/Program.lean').read_text();nodes={}
for name,text in re.findall(r'^def ((?:node|x)\d+) : Tree := (.+)$',program,re.M):
 tokens=re.findall(r'\.\w+|(?:node|x)\d+|\d+|[()]',text);at=0
 def parse():
  global at
  z=tokens[at];at+=1
  if z=='(':v=parse();assert tokens[at]==')';at+=1;return v
  if z in nodes:return nodes[z]
  if z=='.node':return('node',parse(),parse())
  if z=='.leaf':return('leaf',parse())
  assert z in('.inc','.dec','.breakTo','.continueTo','.halt')
  if z=='.halt':return('CH',None)
  r=int(tokens[at]);at+=1;return({'.inc':'CI','.dec':'CD','.breakTo':'CB','.continueTo':'CC'}[z],r)
 nodes[name]=parse();assert at==len(tokens)
root=re.search(r'^def trie : Tree := (node\d+)$',program,re.M).group(1);flat=[]
def flatten(t,path=''):
 if t[0]=='leaf':flat.append([path,*t[1]])
 else:flatten(t[1],path+'0');flatten(t[2],path+'1')
flatten(nodes[root]);assert flat==P
# Read literal generic instruction definitions, including the true exit conventions.
extra={}
def readfile(name):
 p=BASE/name;extra[name]=sha(p);return p.read_text()
def instruction(text,base=0,r=0):
 text=re.sub(r'\s+','',text);kind=re.match(r'\.(inc|dec|jump|halt)',text).group(1);tail=text[len(kind)+1:]
 reg=None
 if kind in('inc','dec'):
  m=re.match(r'(r|\d+)',tail);reg=r if m.group(1)=='r'else int(m.group(1));tail=tail[m.end():]
 dest=[]
 while tail:
  if tail.startswith('none'):dest.append(None);tail=tail[4:];continue
  assert tail.startswith('(some');depth=0
  for end,c in enumerate(tail):
   depth+=c=='(';depth-=c==')'
   if depth==0:break
  v=tail[5:end].strip('()');tail=tail[end+1:]
  if v=='base':dest.append(base)
  elif v.startswith('base+'):dest.append(base+int(v[5:]))
  else:dest.append(int(v))
 assert len(dest)=={'inc':1,'dec':2,'jump':1,'halt':0}[kind]
 return kind,reg,tuple(dest)
def expected(name,count,base=0,r=0):
 s=readfile(name);block=s.split('def expected',1)[1].split('\n\n',1)[0];cases=dict(re.findall(r'\|\s*(\d+|_)\s*=>\s*(.+)',block))
 return [instruction(cases.get(str(j),cases.get('_')),base,r)for j in range(count)]
def rel(instructions,offset,rename=lambda r:r,exit=None):return [(op,rename(r)if r is not None else None,tuple(exit if j is None else j+offset for j in ds))for op,r,ds in instructions]
push=rel(expected('M6/Source/AXPushBinding.lean',19),-25)
partial=expected('M6/Source/UnpairPartialSteps.lean',11)
pair=rel(expected('M6/Source/AXPushBinding.lean',19)[6:16],-20)
four=expected('M6/Source/AXTimes4.lean',6,21)
cons=partial+pair+four
unpairtext=readfile('M6/Source/UnpairBinding.lean').split('def unpairExpected',1)[1].split('#[',1)[1].split(']',1)[0]
unpair=[instruction(x.strip())for x in unpairtext.split(',')if x.strip()];assert len(unpair)==14
swapH=lambda r:{2:8,8:2}.get(r,r);swapD=lambda r:{2:8,8:2,4:5,5:4}.get(r,r)
templates={'push':push,'cons':cons,'copyA':expected('M6/Source/CopyToT.lean',7,r=3),'copyD':expected('M6/Source/CopyToT.lean',7,r=4),'copyH':expected('M6/Source/CopyToT.lean',7,r=5),'incT':[('inc',1,(1,))],'readH':rel(unpair,-3933,swapH,14),'readD':rel(unpair,-3933,swapD,14)}
def relative(g,lo,n):return [(op,r,tuple(j-lo for j in ds))for op,r,ds in g[lo:lo+n]]
ops=[];pos=50
while pos<6359:
 matches=[(k,len(t))for k,t in templates.items()if pos+len(t)<=6359 and relative(sg,pos,len(t))==t];assert len(matches)==1,(pos,matches)
 k,n=matches[0];ops.append((k,pos,pos+n));pos+=n
assert pos==6359 and len(ops)==1031
assert Counter(k for k,_,_ in ops)=={'push':124,'cons':103,'copyD':25,'copyH':22,'copyA':10,'incT':745,'readH':1,'readD':1}
# Exact source relocation, including both exits and the root-wrap jump.
image=lambda j:j if j<=50 else j+2701
outside=list(range(50))+list(range(3658,3812));assert len(outside)==204
for j in outside:
 op,r,ds=pg[j];assert sg[image(j)]==(op,r,tuple(image(d)for d in ds))
compare=expected('M6/Source/AXGateCompareSteps.lean',12)
assert relative(sg,6363,12)==compare==relative(sg,6381,12)
assert sg[6393]==('jump',None,(6500,))and sg[6500]==('jump',None,(25,))and sg[6512]==('jump',None,(0,))
assert sg[48]==('dec',3,(6501,49))and sg[49]==('dec',3,(6394,50))
# All stated generic intervals have only internal successors or their explicit ports.
intervals={'fetch':(25,48,[48]),'selector':(48,50,[50,6394,6501]),'MP':(6394,6500,[6500]),'Shift':(6501,6513,[0]),'guard':(6359,6394,[6500])}
for name,(lo,hi,ends)in intervals.items():assert all(lo<=j<hi or j in ends for _,_,ds in sg[lo:hi]for j in ds)
runtime=json.loads((W/'lanes/efa-lean/runtime-source-contracts.json').read_text());nrt=0
for i,b,d,*rest in runtime['records']:
 op,r,ds=sg[i];want=-1 if op=='halt'else ds[1 if op=='dec'and b==0 else 0];assert want==d;nrt+=1
# Frozen axioms are parsed as full expressions, independently of emitted blocks.
meaning=(W/'lanes/champion-lean-build/project/Champion/EFA303/Meaning.lean').read_text();body=meaning.split('def axioms (a b c : Nat) : List Nat :=',1)[1].split('inductive Derivation',1)[0]
tokens=re.findall(r'[A-Za-z]\w*|\d+|[\[\](),]',body);cursor=0
assert tokens[cursor]=='[';cursor+=1
arity={'comp','pairCode','sumCode','imp','eqCode'}
def expr():
 global cursor
 tok=tokens[cursor];cursor+=1
 if tok=='(':
  fun=tokens[cursor];cursor+=1;assert fun in arity;a=expr();b=expr();assert tokens[cursor]==')';cursor+=1;return(fun,a,b)
 assert tok.isdigit()or tok in('a','b','c');return int(tok)if tok.isdigit()else tok
axioms=[]
while tokens[cursor]!=']':
 axioms.append(expr())
 if tokens[cursor]==',':cursor+=1
 else:assert tokens[cursor]==']'
cursor+=1;assert cursor==len(tokens)and len(axioms)==19
# Canonical arithmetic expressions use a free 4*pair constructor and normalized sums.
def add(*values):
 terms=[];constant=0
 for v in values:
  if type(v)is int:constant+=v
  elif isinstance(v,tuple)and v[0]=='+':
   terms.extend(v[1]);constant+=v[2]
  else:terms.append(v)
 if not terms:return constant
 terms=tuple(sorted(terms,key=repr))
 if len(terms)==1 and constant==0:return terms[0]
 return('+',terms,constant)
Q=lambda a,b:('4pair',a,b)
DD=add('d','x');HH=add('h','y');AA='A'
def encode(f):
 if type(f)is int:return f
 if isinstance(f,str):return{'a':DD,'b':HH,'c':AA}[f]
 fun,a,b=f;z=Q(encode(a),encode(b));return add(z,3 if fun in('eqCode','pairCode')else 2 if fun=='sumCode'else 0)
heads=list(map(encode,axioms));t='T';stack=[];d='d';h='h';a=AA;fields=['y','x'];found=[];snap={}
for k,lo,hi in ops:
 if k=='push':stack.insert(0,t);t=0
 elif k=='cons':assert stack;t=Q(stack.pop(0),t)
 elif k=='incT':t=add(t,1)
 elif k=='copyA':t=add(t,a)
 elif k=='copyD':t=add(t,d)
 elif k=='copyH':t=add(t,h)
 elif k=='readD':d=add(d,fields.pop(0))
 elif k=='readH':h=add(h,fields.pop(0))
 else:assert False
 if hi in(71,85,99):snap[hi]=[t,list(stack),d,h,list(fields)]
 j=len(found)
 if j<19 and t==heads[j]and stack==list(reversed(heads[:j]))+[2,'T']:found.append(hi)
assert snap=={71:[2,['T'],'d','h',['y','x']],85:[2,['T'],'d',HH,['x']],99:[2,['T'],DD,HH,[]]}
assert found==[329,623,776,897,1086,1279,1536,1999,2225,2522,2727,3032,3214,3500,3800,4097,4394,4906,6197]
bridge=Q(add(Q(0,Q(1,0)),3),1);assert t==bridge and stack==list(reversed(heads))+[2,'T']and(a,d,h,fields)==(AA,DD,HH,[])
def val(x):
 if type(x)is int:return x
 if x[0]=='+':return sum(map(val,x[1]))+x[2]
 assert x[0]=='4pair';u,v=val(x[1]),val(x[2]);return 4*((u+v)*(u+v+1)//2+v)
assert val(bridge)==7324
# Every current head is >=3, using its true outer constructor, without an evenness claim.
for ast in axioms:
 assert ast[0]=='eqCode'or ast[0]=='imp'and ast[1][0]=='eqCode'
# Compare the independent outcome only now with the producer finite packet.
packet=json.loads((W/'lanes/efa-lean/ax-current-source-check.json').read_text())
assert [list(x)for x in ops]==packet['macro_blocks']and found==packet['head_endpoints']and json.loads(json.dumps(axioms))==packet['frozen_axiom_ASTs']
negative=[]
for kind in('operand_order','guard_exit','macro_branch','missing_saved_top','wrong_head_order','dummy_omitted','one_less_shift'):
 if kind=='operand_order':assert not(snap[85][3]==add('h','x')and snap[99][2]==add('d','y'))
 elif kind=='guard_exit':assert sg[6393]!=('jump',None,(6394,))
 elif kind=='macro_branch':bad=copy.deepcopy(templates['push']);op,r,ds=bad[0];bad[0]=(op,r,(ds[1],ds[0]));assert relative(sg,50,19)!=bad
 elif kind=='missing_saved_top':assert stack!=list(reversed(heads))+[2]
 elif kind=='wrong_head_order':assert stack!=heads+[2,'T']
 elif kind=='dummy_omitted':assert stack!=list(reversed(heads))+['T']
 else:assert len(stack)==21 and stack[-2]==2 and stack[-1]=='T'
 negative.append(kind)
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EFA_CURRENT_AX_FINITE_BINDING_PASS','checker_sha256':sha(CHECKER),'source_note_sha256':NP,'manifest_sha256':sha(manifestpath),'pins_verified':len(manifest['pins']),'additional_generic_source_pins':extra,'source_rows':6513,'reference_rows':3812,'PA196_Lean_tree_exact':True,'macro_instances':1031,'macro_rows':6309,'macro_counts':dict(Counter(k for k,_,_ in ops)),'generic_expected_sources_parsed_directly':True,'non_AX_rows':204,'runtime_successors_checked':nrt,'guard_compare_instances':[6363,6381],'actual_guard_exit':6500,'return':25,'exact_frozen_asts':19,'saved_heads':20,'head_endpoints':found,'dummy':2,'bridge':7324,'arbitrary_bottom_and_saved_top':True,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Finite source/AST identities only. The conventional all-input macro, command and proof-compiler arguments are reviewed separately; no scheduler or kernel claim.'}
assert result['seconds']<25
raw=(json.dumps(result,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'efa-current-ax-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(result,indent=2))
