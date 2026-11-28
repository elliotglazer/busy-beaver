from pathlib import Path
from functools import cache
import json,re,hashlib
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/"inputs"
D=ROOT/'goal-resume-20261127'
S=json.loads((D/'source.json').read_text())
REF=ROOT/'consistency-calculus-20261119/review/zf-emitter-reference'
oldtree=(ROOT/'consistency-calculus-20261119/zf/baseline/ProofSources/M207/SourceTreeData.lean').read_text()
nodes={}
for i,raw in re.findall(r'def node([0-9]+) : Tree := (.+)',oldtree):
 children=re.findall(r'node([0-9]+)',raw)
 nodes[int(i)]=tuple(map(int,children)) if children else raw
@cache
def flat(i):
 v=nodes[i]
 if isinstance(v,str):
  m=re.search(r'\.(dec|inc|halt|breakTo|continueTo)\b(?: (\d+))?',v)
  return [(m[1],int(m[2] or 0))]
 return flat(v[0])+flat(v[1])
old=flat(196)
phys=[6,2,0,4,3,7,8,5,1]
a0=[(i,op,reg) for i,(op,reg) in enumerate(old) if op in ('inc','dec','halt')]
removed=set(S['removed'])
a1=[(i,op[0],op[1] if len(op)>1 else 0) for i,op in enumerate(S['cfg']) if i not in removed and op[0] in ('inc','dec','halt')]
assert len(a0)==len(a1),(len(a0),len(a1))
assert all(u==v and (u=='halt' or p==q) for (_,u,p),(_,v,q) in zip(a0,a1)),list(zip(a0,a1))[:12]
match={i:j for (i,*_),(j,*_) in zip(a0,a1)}
ops=re.findall(r'\.(\w+)',re.search(r'def program : List Op := \[(.*?)\]',(REF/'AXArithmetic.lean').read_text(),re.S)[1])
bind={}
for path in REF.glob('ModelNativeAXBindings*.lean'):
 for k,op,a,b in re.findall(r'theorem op_(\d+) : Realizes \(M:=M\) \.(\w+) (\d+) (\d+)',path.read_text(encoding='utf8')):bind[int(k)]=(op,int(a),int(b))
assert len(bind)==len(ops)==305
def mapped(i):
 while i not in match:
  i+=1
 return match[i]
if __name__=='__main__':
 print('ARITH',len(a0),'END:',[(k,bind[k],mapped(bind[k][1]),mapped(bind[k][2])) for k in [0,8,29,147,148,155,165,180,200,304]])
 print('STARTS',json.loads((ROOT/'consistency-calculus-20261119/zf/head-permutation-intake.json').read_text())['output_push_indices'])
