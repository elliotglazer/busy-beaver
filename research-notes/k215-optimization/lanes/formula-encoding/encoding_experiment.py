from __future__ import annotations
import sys,json,hashlib,itertools
from pathlib import Path
from functools import cache
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT/'upstream/candidate-k215'),str(ROOT/'upstream/candidate-k215/code'),str(ROOT.parent/'emitter-sharing')]
import source_language as s,build221 as b,source_splice as sp
BASE=Path(r"C:\Users\glaze\Documents\Codex\2026-10-20\k230-pa-mm0\work\pa-mm0\reference\k215\upstream")
@cache
def flat(t):return (t,) if s.leaf(t) else flat(t[0])+flat(t[1])
rows=json.loads((BASE/'sites215.json').read_bytes());tree=s.tree(rows);T=b.read_table((BASE/'k215.native.tm').read_bytes());groups,paths=b.decoder_map(T,tree)
q=lambda i:b.sole(groups,i)
mac={'a':q(98),'b':q(12),'c':q(166),'I':q(90),'Z':q(98)[0],'+':('CI',1)}
mac['F']=(mac['Z'],mac['+'])
for k in ('a','b','c'):mac['L'+k]=mac[k][1]
mac['cp2']=(mac['c'],(mac['+'],mac['+']))
def double_increment(t):
 if s.leaf(t):return (t,t) if t==('CI',1) else t
 return tuple(double_increment(x) for x in t)
mac['c2']=(mac['c'][0],double_increment(mac['c'][1]))
for i,k in enumerate(['R','Q','E'],1):mac[k]=(mac['I'],sp.serial([mac['+']]*i))
patterns=sorted([(flat(v),k) for k,v in mac.items() if k not in ('cp2','c2')],key=lambda x:-len(x[0]))
word=flat(tree)
def tokenize(lo,hi):
 at=lo;result=[]
 while at<hi:
  for w,k in patterns:
   if at+len(w)<=hi and word[at:at+len(w)]==w:
    result.append((k,at,at+len(w)));at+=len(w);break
  else:raise ValueError(('No macro',at,word[at]))
 return result
I=lambda a,b:('I',a,b)
R=lambda a,b:('R',a,b)
Q=lambda a,b:('Q',a,b)
E=lambda a,b:('E',a,b)
N=lambda a:I(a,'F')
def req(b,k,m):return Q(b,I(m,N(Q(b,I(m,N(R(b,k)))))))
def clos(a,b,k,m):return Q(b,I(R(b,k),N(Q(a,I(m,N(Q(a,I(Q(k,I(R(k,a),R(k,b))),req(b,k,m)))))))))
def nks(a,b,c):return Q(c,I(clos(a,b,c,c),N(req(b,c,c))))
def req_minus(b,k,m):return I(Q(b,I(R(b,k),m)),Q(b,m))
def clos_minus(a,b,k,m):return Q(b,I(R(b,k),N(Q(a,I(Q(a,I(Q(k,I(R(k,a),R(k,b))),req_minus(b,k,m))),m)))))
def nks_minus(a,b,c):return Q(c,I(clos_minus(a,b,c,c),N(req_minus(b,c,c))))
def req_pulled(b,k,m):return Q(b,I(Q(b,I(R(b,k),m)),m))
def nks_variant(a,b,c,pull_closure=False,pull_root=False):
 req1=req_pulled if pull_closure else req_minus
 req2=req_pulled if pull_root else req_minus
 closure=Q(b,I(R(b,c),N(Q(a,I(Q(a,I(Q(c,I(R(c,a),R(c,b))),req1(b,c,c))),c)))))
 return Q(c,I(closure,N(req2(b,c,c))))
def nks_fixed(pull_closure=False,pull_root=False):
 a,b,k,m='Z','F','cp2','c'
 req1=req_pulled if pull_closure else req_minus
 req2=req_pulled if pull_root else req_minus
 closure=Q(b,I(R(b,k),N(Q(a,I(Q(a,I(Q(k,I(R(k,a),R(k,b))),req1(b,k,m))),m)))))
 return Q(k,I(closure,N(req2(b,k,m))))
def nks_fixed_double(reverse=False,pull_closure=True,pull_root=True):
 a,b=('F','Z') if reverse else ('Z','F');k=m='c2'
 req1=req_pulled if pull_closure else req_minus
 req2=req_pulled if pull_root else req_minus
 closure=Q(b,I(R(b,k),N(Q(a,I(Q(a,I(Q(k,I(R(k,a),R(k,b))),req1(b,k,m))),m)))))
 return Q(k,I(closure,N(req2(b,k,m))))
def nks_fixed_positive(reverse=False):
 a,b=('F','Z') if reverse else ('Z','F');k,m='cp2','c'
 return Q(k,I(clos(a,b,k,m),N(req(b,k,m))))
def parse(tokens):
 st=[];sub=[]
 for k,lo,hi in tokens:
  if k in ['a','b','c','F','Z']:node=k;start=lo
  else:
   right,_,_=st.pop();left,start,_=st.pop();node=(k,left,right)
  st.append((node,start,hi));sub.append((node,start,hi))
 assert len(st)==1,st
 return st[0][0],sub
@cache
def postfix(f):return (f,) if isinstance(f,str) else postfix(f[1])+postfix(f[2])+(f[0],)
def main():
 old,sub=parse(tokenize(2885,4482));assert old==nks('a','b','c'),(old,nks('a','b','c'))
 print('baseline',s.metrics(tree));print('old_nks_tokens',len(postfix(old)),'new',len(postfix(nks_minus('a','b','c'))))
 info={'baseline_metrics':s.metrics(tree),'old_nks_interval':[2885,4482],'old_nks':old,'new_nks':nks_minus('a','b','c'),'old_tokens':postfix(old),'new_tokens':postfix(nks_minus('a','b','c'))}
 (ROOT/'nks-rewrite.json').write_text(json.dumps(info,indent=2)+'\n')
 print('old', ' '.join(info['old_tokens']));print('new',' '.join(info['new_tokens']))
if __name__=='__main__':main()
