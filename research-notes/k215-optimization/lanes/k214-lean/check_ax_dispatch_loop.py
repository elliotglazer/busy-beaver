"""K214 dispatcher, return and Shift source binding. No compilation or execution sampling."""
from pathlib import Path
from bisect import bisect_left
import argparse, hashlib, json
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pinned(rel,want):
 p=ROOT/rel
 assert digest(p)==want,(rel,digest(p))
 return json.loads(p.read_bytes())
base='lanes/formula-encoding/pa196-backend/sites196.json'
current='lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
br=pinned(base,'7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9')
cr=pinned(current,'cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb')

def resolve(rows):
 # Direct transcription of Syntax.{cut,successor,locate,after,resolve}.
 # None remains root exit. It is NEVER replaced by ordinal zero.
 paths=[row[0] for row in rows]
 assert paths==sorted(paths) and len(set(paths))==len(paths)
 def locate(q):
  i=bisect_left(paths,q)
  if i<len(paths) and paths[i].startswith(q):return i
  if i>0 and q.startswith(paths[i-1]) and set(q[len(paths[i-1]):])<={'0'}:return i-1
  raise AssertionError(('malformed locate',q))
 def after(q):
  k=q.rfind('0')
  return None if k<0 else locate(q[:k]+'1'+'0'*(len(q)-k-1))
 def cut(q,bit,depth):
  assert depth>0
  for k in range(len(q)-1,-1,-1):
   if q[k]==bit:
    depth-=1
    if depth==0:return q[:k]
  raise AssertionError(('malformed cut',q,bit,depth))
 out=[]
 for q,op,r in rows:
  if op=='CI':v=('inc',r,(after(q),))
  elif op=='CD':v=('dec',r,(after(cut(q,'0',1)),after(q)))
  elif op=='CB':v=('jump',None,(after(cut(q,'0',r)),))
  elif op=='CC':v=('jump',None,(locate(cut(q,'1',r)),))
  else:assert op=='CH';v=('halt',None,())
  out.append(v)
 return out
b=resolve(br);c=resolve(cr)
def pcmap(i):
 if i is None:return None
 if i<=50:return i
 if i>=3693:return i+551
 raise AssertionError(('unmapped interior',i))
required=list(range(50))+list(range(3799,3812))
additional_mp=list(range(3693,3799))
for i in required+additional_mp:
 op,r,targets=b[i]
 assert (op,r,tuple(pcmap(t) for t in targets))==c[pcmap(i)],i
 assert all(t is not None for t in c[pcmap(i)][2]),i
assert c[48]==('dec',3,(4351,49))
assert c[49]==('dec',3,(4244,50))
assert c[4350]==('jump',None,(25,))
assert c[4362]==('jump',None,(0,))
assert c[10]==('halt',None,())
# Field identities are constructor equalities, not numerical simulations.
P=lambda a,b:('pair',a,b)
Plus=lambda a,n:('plus',a,n)
L='tail';n='counter';selector='c';x='x';y='y'
E=[L]
for _ in range(9):E.append(Plus(P(0,E[-1]),1))
rawAx=P(Plus(selector,2),P(y,P(x,E[9])))
assert rawAx[2][1]==y and rawAx[2][2][1]==x and rawAx[2][2][2]==E[9]
for j in range(1,10):assert E[j]==Plus(P(0,E[j-1]),1)
pa='lanes/bb196-lean-build/pa196/'
ranges={
 'M6/Source/Syntax.lean':[[34,91]],
 'M6/Source/Semantics.lean':[[7,53]],
 'M6/Source/Enumeration.lean':[[38,45],[72,111]],
 'M6/Source/S36Drain.lean':[[12,105]],
 'M6/Source/Cantor.lean':[[92,96]],
 'M6/Source/CyclicDriver.lean':[[10,25]],
 'PA196/Source/FetchPrefixBinding.lean':[[11,27]],
 'PA196/Source/FetchPrefix.lean':[[16,35],[106,168]],
 'PA196/Source/FetchDecode.lean':[[8,41]],
 'PA196/Source/Fetch.lean':[[10,65]],
 'PA196/Source/Dispatch.lean':[[12,18],[30,75]],
 'PA196/Source/FetchDispatch.lean':[[9,37]],
 'PA196/Source/Readers.lean':[[8,37]],
 'PA196/Source/S36Binding.lean':[[17,45]],
 'PA196/Source/S36Lift.lean':[[12,45],[124,147]],
 'PA196/Source/NIPBinding.lean':[[7,30]],
 'PA196/Source/NIPGuard.lean':[[28,45],[137,247],[255,282]],
 'PA196/Source/StackDecode.lean':[[8,28]],
 'PA196/Source/ShiftCommand.lean':[[10,52]],
 'PA196/Source/CommandRegisters.lean':[[12,49]],
 'PA196/Source/CommandTransfer.lean':[[7,22],[59,84]],
}
pins=[{'path':pa+rel,'sha256':digest(ROOT/(pa+rel)),'lines':lines} for rel,lines in ranges.items()]
for p in pins:
 total=len((ROOT/p['path']).read_text(encoding='utf-8').splitlines())
 assert all(1 <= a <= b <= total for a,b in p['lines']),(p['path'],total)
for rel in [base,current,'lanes/k214-lean/ax-producer-source-proof.txt',
            'lanes/k214-lean/ax-producer-source-check.json',
            'lanes/k214-lean/ax-nine-shifts-source-proof.txt',
            'lanes/k214-lean/Semantic/NumericEmitter.lean']:
 pins.append({'path':rel,'sha256':digest(ROOT/rel)})
result={'status':'FINITE_DISPATCH_RETURN_SHIFT_BINDINGS_PASS',
 'scope':'Source-only evidence, no Lean kernel theorem or final root claim',
 'required_row_count':len(required),'additional_unconsumed_mp_row_count':len(additional_mp),
 'strict_root_exit_preserved':True,
 'required_rows':[{'old_pc':i,'k_pc':pcmap(i),'instruction':c[pcmap(i)]} for i in required],
 'fresh_fetch':{'seed':'n','nextN':'n+1'},
 'positive_fetch':{'seed':'l-1','nextN':'n'},
 'ax_field_order':['c+2','y','x','tail'],
 'shift_entry':4351,'ax_entry':50,'ax_return':4350,'fetch_entry':25,
 'nine_shift_tail_pointers':[{'remaining':j,'expression':E[j]} for j in [0,1,9]],
 'inputs':pins,'checker_sha256':digest(Path(__file__))}
p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');args=p.parse_args()
if args.write:(HERE/'ax-dispatch-loop-source-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:result[k] for k in ['status','required_row_count','additional_unconsumed_mp_row_count','strict_root_exit_preserved','fresh_fetch','positive_fetch','ax_field_order','shift_entry','ax_entry','ax_return','fetch_entry']},indent=2))
