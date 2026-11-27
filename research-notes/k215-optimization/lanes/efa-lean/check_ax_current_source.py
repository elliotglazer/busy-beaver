"""EFA303 primitive AX binding and symbolic emitted-family identity. No Lean build."""
from pathlib import Path
import sys,json,hashlib,re,time,collections,datetime
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parents[2];O=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
S=R/'lanes/efa-runtime/efa-next/efa19-identity25.sites.json'
P=R/'lanes/formula-encoding/pa196-backend/sites196.json'
M=R/'lanes/champion-lean-build/project/Champion/EFA303/Meaning.lean'
sys.path.insert(0,str(R/'lanes/equality-seed'));import check_source_binding as binding
sys.path.insert(0,str(R/'lanes/formula-encoding/pa196-backend'));import baseline
start=time.perf_counter()
cr,cg=binding.read(S,'f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc')
br,bg=binding.read(P,'7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9')
assert len(cr)==6513 and len(br)==3812 and br==[list(r)for r in baseline.rows]
packetpath=O/'runtime-source-contracts.json';packet=json.loads(packetpath.read_text(encoding='utf-8'))
assert sha(packetpath)=='19c3f6a9781cf9639e91bcaee66955f8a8d7734092b8982ab9f22903c8b2e1fb'
for i,b,d,e,t,f,D in packet['records']:
 assert d==(-1 if cr[i][1]=='CH'else cg[i][1 if b==0 else 0])
shared=R/'lanes/bb196-lean-build/pa196/PA196/Program.lean'
assert shared.read_text(encoding='utf-8')==(R/'lanes/formula-encoding/pa196-backend/upstream/PA196/Program.lean').read_text(encoding='utf-8')
def signature(rows,g,lo,hi):
 ans=tuple((r[1]if r[1]in('CI','CD','CH')else'JUMP',r[2]if r[1]in('CI','CD')else None,tuple(j-lo for j in g[i]))for i,r in enumerate(rows[lo:hi],lo))
 assert all(0<=j<=hi-lo for _,_,ts in ans for j in ts)
 return ans
templates={'push':(50,69),'copyH':(69,76),'copyD':(95,102),'copyA':(389,396),'cons':(102,129),'incT':(129,130),'readH':(131,145),'readD':(224,238)}
sigs={k:signature(br,bg,*span)for k,span in templates.items()}
delta=len(cr)-len(br);guard=3658+delta;exit=3799+delta
assert(delta,guard,exit)==(2701,6359,6500)
ops=[];at=50
while at<guard:
 matches=[]
 for k,(lo,hi)in templates.items():
  end=at+hi-lo
  if end>guard:continue
  try:z=signature(cr,cg,at,end)
  except AssertionError:continue
  if z==sigs[k]:matches.append((k,end))
 assert len(matches)==1,(at,matches)
 k,end=matches[0];ops.append((k,at,end));at=end
 assert time.perf_counter()-start<25
assert at==guard
# Resolved all-input guard and every non-AX primitive are exactly relocated.
def pc(i):return i if i<=50 else i+delta
outside=list(range(50))+list(range(3658,len(br)))
for i in outside:
 j=pc(i);assert br[i][1:]==cr[j][1:] and list(map(pc,bg[i]))==cg[j],(i,j)
assert cg[guard+34]==[exit] and cg[exit]==[25]
I=lambda a,b:('I',a,b)
def add(a,b):
 if a==0:return b
 if b==0:return a
 if isinstance(a,int)and isinstance(b,int):return a+b
 if isinstance(b,int)and isinstance(a,tuple)and a[0]=='add'and isinstance(a[2],int):return('add',a[1],a[2]+b)
 return('add',a,b)
D=add('d','x');H=add('h','y');A='A';T='T'
# Parse the EXACT frozen list, not the historical formula supplier.
meaning=M.read_text(encoding='utf-8')
body=meaning.split('def axioms (a b c : Nat) : List Nat :=',1)[1].split('inductive Derivation',1)[0]
exprs=[s.strip()for s in body.strip().removeprefix('[').removesuffix(']').split(',')]
assert len(exprs)==19
arity={k:2 for k in('comp','pairCode','sumCode','imp','eqCode')}
def parse(s):
 ts=re.findall(r'[A-Za-z][A-Za-z0-9]*|[0-9]+|[()]',s);at=0
 def go():
  nonlocal at
  z=ts[at];at+=1
  if z=='(':
   name=ts[at];at+=1;assert name in arity
   x=go();y=go();assert ts[at]==')';at+=1;return(name,x,y)
  assert z not in(')',)+tuple(arity)
  return int(z)if z.isdigit()else z
 f=go();assert at==len(ts);return f
frozen=list(map(parse,exprs))
def encode(f):
 if isinstance(f,int):return f
 if isinstance(f,str):return {'a':D,'b':H,'c':A}[f]
 op,a,b=f;a,b=encode(a),encode(b);t=I(a,b)
 return add(t,3)if op in('eqCode','pairCode')else add(t,2)if op=='sumCode'else t
heads=list(map(encode,frozen));bridge=I(add(I(0,I(1,0)),3),1)
t=T;a=A;d='d';h='h';stack=[];fields=['y','x'];snapshots={};head_ends=[]
for op,lo,hi in ops:
 if op=='push':stack.insert(0,t);t=0
 elif op=='cons':assert stack,('underflow',lo);t=I(stack.pop(0),t)
 elif op=='copyA':t=add(t,a)
 elif op=='copyD':t=add(t,d)
 elif op=='copyH':t=add(t,h)
 elif op=='incT':t=add(t,1)
 elif op=='readH':h=add(h,fields.pop(0))
 elif op=='readD':d=add(d,fields.pop(0))
 else:assert False,op
 if hi in(71,85,99,guard):snapshots[hi]=(t,list(stack),d,h,list(fields))
 j=len(head_ends)
 if j<19 and t==heads[j] and stack==list(reversed(heads[:j]))+[2,T]:head_ends.append(hi)
assert snapshots[71]==(2,[T],'d','h',['y','x'])
assert snapshots[85]==(2,[T],'d',H,['x'])
assert snapshots[99]==(2,[T],D,H,[])
assert len(head_ends)==19 and head_ends[-1]<guard
assert t==bridge and stack==list(reversed(heads))+[2,T]
assert(a,d,h,fields)==(A,D,H,[])
def value(f):
 if isinstance(f,int):return f
 op,x,y=f;x=value(x);y=value(y)
 return x+y if op=='add'else 4*((x+y)*(x+y+1)//2+y)
assert value(bridge)==7324
# Guard row transplantation is checked for all35 rows, including both comparison endpoints.
assert signature(cr,cg,guard+4,guard+16)==signature(br,bg,3662,3674)
assert signature(cr,cg,guard+22,guard+34)==signature(br,bg,3680,3692)
# First post-guard/source-command boundaries and full MP relocation are exact.
assert cr[48][1:]==['CD',3]and cg[48]==[6501,49]
assert cr[49][1:]==['CD',3]and cg[49]==[6394,50]
assert cg[6512]==[0]
# Three intentional family mutations must fail the free-expression identity.
neg=[]
wrong=heads[:];wrong[0],wrong[1]=wrong[1],wrong[0]
assert stack!=list(reversed(wrong))+[2,T];neg.append('wrong emission order')
assert stack!=list(reversed(heads))+[2];neg.append('omitted saved arbitrary top')
assert stack!=list(reversed(heads))+[T];neg.append('omitted dummy2')
paths=[S,P,M,packetpath,Path(__file__),shared,R/'lanes/equality-seed/check_source_binding.py',R/'lanes/formula-encoding/pa196-backend/baseline.py',R/'lanes/k214-lean/ax-producer-source-proof.txt',R/'lanes/efa-runtime/efa-next/check_identity25_commands.py',R/'lanes/efa-runtime/efa-next/identity25-command-contract.json']
source_ranges={'M6/Source/AXMacro.lean':[[8,43]],'M6/Source/AXMacroSound.lean':[[10,118]],'M6/Source/AXMacroPlan.lean':[[5,26]],'M6/Source/AXSymbolic.lean':[[8,87]],'M6/Source/AXPushParam.lean':[[10,66]],'M6/Source/AXCons.lean':[[18,43]],'M6/Source/CopyToT.lean':[[8,18]],'M6/Source/AXGateCompare.lean':[[9,118]],'PA196/Source/Readers.lean':[[8,84]],'PA196/Source/AXGate.lean':[[10,114]],'PA196/Commands/Store.lean':[[8,75]],'PA196/Commands/Compiler.lean':[[31,108]]}
base=R/'lanes/bb196-lean-build/pa196'
pins=[{'path':str(p.relative_to(R)).replace('\\','/'),'sha256':sha(p)}for p in paths]+[{'path':str((base/p).relative_to(R)).replace('\\','/'),'sha256':sha(base/p),'lines':rs}for p,rs in source_ranges.items()]
result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'EXACT_CURRENT_AX_SOURCE_AND_SYMBOLIC_FAMILY_PASS','kernel_claim':False,'entry':50,'macro_exit':guard,'guard_exit':exit,'return':25,'guard_relocation':delta,'macro_rows':guard-50,'guard_rows':35,'macro_count':len(ops),'macro_counts':dict(collections.Counter(k for k,_,_ in ops)),'macro_blocks':ops,'template_spans':templates,'head_endpoints':head_ends,'frozen_axiom_ASTs':frozen,'stack_top_first':'reverse(Calculus.axioms(D,H,A)) ++ [2,oldTop] over arbitrary bottom W','final_top_before_guard':7324,'final_top_after_guard':'0 iff A=D or A=H; otherwise7324','prefix_boundaries':[71,85,99],'outside_AX_rows_exact':len(outside),'mp_rows_exact':106,'all_cons_have_explicit_stack_entry':True,'negative_controls':neg,'seconds':time.perf_counter()-start,'pins':pins}
assert time.perf_counter()-start<25
out=O/'ax-current-source-check.json';out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in result.items()if k not in('macro_blocks','pins','frozen_axiom_ASTs')},indent=2));print('result',sha(out))
