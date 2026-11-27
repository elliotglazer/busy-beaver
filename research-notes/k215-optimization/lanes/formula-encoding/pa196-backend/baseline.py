from pathlib import Path
from functools import cache
import re,json,hashlib,sys
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'upstream/candidate-k215'),str(HERE.parent/'upstream/candidate-k215/code'),str(HERE.parent.parent/'emitter-sharing')]
import source_language as s,build221 as b,source_splice as sp
N={}
program=(HERE/'upstream/PA196/Program.lean').read_text(encoding='utf-8')
for name,rhs in re.findall(r'^def (\w+) : Tree := \.node (.+)$',program,re.M):
 args=re.findall(r'\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) \d+\)\)|\(\.leaf \(\.halt\)\)|\b(?:node|x)\d+\b',rhs)
 assert len(args)==2,(name,rhs,args)
 def arg(x):
  if x in N:return N[x]
  v=re.fullmatch(r'\(\.leaf \(\.(inc|dec|breakTo|continueTo|halt)(?: (\d+))?\)\)',x);assert v,x
  return {'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC','halt':'CH'}[v[1]],None if v[2] is None else int(v[2])
 N[name]=tuple(arg(x) for x in args)
trie=re.search(r'def trie : Tree := (\w+)',program)[1];tree=N[trie];rows=s.sites(tree)
raw=(HERE/'upstream/PA196/Table.lean').read_text(encoding='utf-8');T={}
pat=r'if q = (\d+) then\s+if read then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)'
for q,w1,d1,n1,w0,d0,n0 in re.findall(pat,raw):
 T[int(q),0]=int(w0=='true'),1 if d0=='true' else -1,int(n0)
 T[int(q),1]=int(w1=='true'),1 if d1=='true' else -1,int(n1)
labels=json.loads(re.search(r'def workingLabels : List Nat := (\[[^\n]+\])',raw)[1]);index={q:i for i,q in enumerate(labels)};index[254]=196
assert len(labels)==196 and set(T)=={(q,b) for q in labels for b in (0,1)}
dense=''.join(f'{index[q]} {b} {T[q,b][0]} {"R" if T[q,b][1]==1 else "L"} {index[T[q,b][2]]}\n' for q in labels for b in (0,1)).encode()
reference=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\bb-champions-audit\pa196\data\pa196.tm').read_bytes()
assert dense==reference
assert hashlib.sha256(dense).hexdigest()=='e8bbccd4cfa325251ca95066db116b5aa766e404b0971c33c02772be1c3617a8'
mac={'a':N['node58'],'b':N['node55'],'c':N['node70'],'I':N['node65'],'Z':N['node49'],'+':('CI',1)}
mac['F']=(mac['Z'],mac['+'])
for i,k in enumerate(('R','Q','E'),1):mac[k]=(mac['I'],sp.serial([mac['+']]*i))
for x in ('a','b','c'):mac['L'+x]=mac[x][1]
@cache
def flat(t):return (t,) if s.leaf(t) else flat(t[0])+flat(t[1])
patterns=sorted([(flat(v),k)for k,v in mac.items()],key=lambda x:-len(x[0]))
def tokenize(tree,lo,hi):
 word=flat(tree);at=lo;out=[]
 while at<hi:
  for w,k in patterns:
   if at+len(w)<=hi and word[at:at+len(w)]==w:out.append((k,at,at+len(w)));at+=len(w);break
  else:raise ValueError(('No macro',at,word[at]))
 return out

def parse(tree,lo,hi,initial=()):
 st=list(initial);nodes=[]
 for k,a,z in tokenize(tree,lo,hi):
  if k in ('a','b','c','F','Z'):node=k;start=a
  else:
   right,_,_=st.pop();left,start,_=st.pop()
   node=(k,right,left) if k=='Q' else (k,left,right)
  st.append((node,start,z));nodes.append((node,start,z))
 return st,nodes
I=lambda a,b:('I',a,b)
R=lambda a,b:('R',a,b)
Q=lambda a,b:('Q',a,b)
E=lambda a,b:('E',a,b)
Nn=lambda a:I(a,'F')
@cache
def postfix(f):
 if isinstance(f,str):return (f,)
 a,b=f[1:]
 if f[0]=='Q':a,b=b,a
 return postfix(a)+postfix(b)+(f[0],)
def qgate(a,b,c):
 point=I(c,R(c,b));sep=Q(b,Nn(I(I(R(a,b),point),Nn(I(R(c,b),c)))))
 return Q(c,I(sep,Nn(point)))
def main():
 groups,paths=b.decoder_map(T,tree)
 assert len(rows)==3812
 ast,nodes=parse(tree,2746,3557);assert ast[0][0]==qgate('a','b','c') and len(ast)==1
 f,_=parse(tree,2258,3658);want=Nn(I(I(E('a','b'),Q('c',E('a','b'))),I(I(R('a','b'),Q('c',R('a','b'))),qgate('a','b','c'))));assert f[0][0]==want
 result={'dense_table_sha256':hashlib.sha256(dense).hexdigest(),'states':196,'rows':len(T),'source_metrics':s.metrics(tree),'defined_source_nodes':len(N),'decoder_states':len(groups),'decoder_roles':sum(map(len,groups.values())),'source_sha256':hashlib.sha256(s.compact(rows)).hexdigest(),'qgate_span':[2746,3557],'bundle_span':[2258,3658],'a_register':5,'b_register':4,'c_register':3,'quantifier_encoding':'4*pair(body,binder)+2','membership_orientation':'container-first','baseline_qgate_ast_verified':True,'baseline_bundle_ast_verified':True}
 (HERE/'baseline.json').write_text(json.dumps(result,indent=2)+'\n');(HERE/'sites196.json').write_bytes(s.compact(rows));print(json.dumps(result,indent=2))
if __name__=='__main__':main()
