"""Independent small source/rank checks; no AX or large trace execution."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,math
H=Path(__file__).resolve().parent;B=H.parents[2];M=B/'lanes/q-machine/viable-alternative'
sp=M/'q-full218/source.sites.json';raw=sp.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
sites=json.loads(raw);assert len(sites)==4702
addresses=[x[0] for x in sites]
def entry(prefix):
 hits=[i for i,s in enumerate(addresses) if s.startswith(prefix) or (prefix.startswith(s) and set(prefix[len(s):])<=set('0'))]
 assert hits
 return min(hits)
def next_address(s):
 k=s.rfind('0')
 return None if k<0 else s[:k]+'1'+'0'*(len(s)-k-1)
def dest(s):
 return None if s is None else entry(s)
def parent_at(s,ch,k):
 for _ in range(k):
  j=s.rfind(ch);assert j>=0;s=s[:j]
 return s
def resolve(i):
 s,op,r=sites[i]
 if op=='CI':return ('inc',r,dest(next_address(s)))
 if op=='CD':return ('dec',r,dest(next_address(parent_at(s,'0',1))),dest(next_address(s)))
 if op=='CB':return ('jump',dest(next_address(parent_at(s,'0',r))))
 if op=='CC':return ('jump',entry(parent_at(s,'1',r)))
 assert op=='CH';return ('halt',)
expected=[('dec',8,27,26),('jump',34),('dec',0,31,28),('inc',8,29),('inc',6,30),('jump',27),('inc',0,32),('dec',6,34,33),('jump',31),('dec',8,42,35),('inc',7,36),('dec',6,38,37),('jump',41),('dec',7,41,39),('inc',6,40),('jump',38),('jump',34),('dec',7,45,43),('inc',8,44),('jump',42),('dec',6,48,46),('inc',3,47),('jump',45),('dec',3,4690,49),('dec',3,4583,50)]
assert [resolve(i) for i in range(25,50)]==expected
assert resolve(4689)==('jump',25) and resolve(4701)==('jump',0)
def one(regs,pc):
 op=resolve(pc)
 if op[0]=='inc':regs[op[1]]+=1;return op[2]
 if op[0]=='dec':
  if regs[op[1]]==0:return op[2]
  regs[op[1]]-=1;return op[3]
 assert op[0]=='jump';return op[1]
def pair(a,b):return (a+b)*(a+b+1)//2+b
def decode(n):
 d=math.isqrt(2*n)
 while d*(d+1)//2>n:d-=1
 while (d+1)*(d+2)//2<=n:d+=1
 y=n-d*(d+1)//2;return d-y,y
def parse(n):
 a,t=decode(n)
 if a==0:return (0,0,0,0),t
 if a==1:
  x,t=decode(t);return (1,x,0,0),t
 y,t=decode(t);x,t=decode(t);return (2,a-2,x,y),t
fetch_count=0
for N in range(12):
 for L in range(12):
  regs=[N,17,23,0,31,37,0,0,L];pc=25;k=0
  while pc!=34:pc=one(regs,pc);k+=1;assert k<1000
  assert k==(2 if L else 7*N+4)
  seed=N if L==0 else L-1
  assert regs==[N+(L==0),17,23,0,31,37,0,0,seed]
  while pc!=48:pc=one(regs,pc);k+=1;assert k<4000
  a,t=decode(seed)
  assert regs==[N+(L==0),17,23,a,31,37,0,0,t]
  fetch_count+=1
tri=lambda n:n*(n+1)//2
rank_count=0;coverage_count=0
for c in range(3,81):
 K=(c+1)**2;r0=tri(c+1)-3
 for N in range(2,c+2):
  for L in range(N):
   if (N,L)==(c+1,0):continue
   seed=N if L==0 else L-1
   NN=N+1 if L==0 else N
   cmd,LL=parse(seed)
   assert max(cmd[1:])<=c and 0<=LL<NN<=c+1
   r=tri(c+1)-tri(N)+L;rr=tri(c+1)-tri(NN)+LL
   assert 0<=rr<r;rank_count+=1
 N,L=2,0;j=0;seen=[]
 while (N,L)!=(c+1,0):
  if L==0:seen.append((N,j))
  cmd,Lnew=parse(N if L==0 else L-1);N=N+1 if L==0 else N;L=Lnew;j+=1
  assert j<=r0<=K
 assert [n for n,jj in seen]==list(range(2,c+1))
 target_j=seen[-1][1];assert target_j+c+1<=r0
 coverage_count+=1
bound_count=0
for c in (3,4,16,64,1000):
 for v in (4,5,16,128,2048):
  p=c+v+256;K=(c+1)**2;F=7*(K+1)
  assert K<p*p and v+c+16<p
  assert 128*K+v+c+16<129*p*p<p**3
  assert F<2**(5+2*p)
  assert p**3+5+2*p<p**4
  bound_count+=1
for q in (261,300,1024):
 assert q**5>=q**4+1 and q**8>=q**5
 # If X=E2(q^4)>=8, X^2>=4X+4; no exponential tower is built.
 for X in (8,16,256):assert X*X>=4*X+4
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_BOUNDED_SOURCE_AND_RANK_CHECK_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),'fetch_cases':fetch_count,'rank_cases':rank_count,'full_counter_coverage_cases':coverage_count,'scalar_bound_cases':bound_count,'all_source_register_indices':sorted({r for _,op,r in sites if op in ('CI','CD')}),'scope':'Small diagnostics supplement the proof review. No AX expansion, command-store run, tower allocation, or binary simulation.'}
out=H/'persistent-enumeration-review-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
