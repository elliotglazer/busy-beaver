"""Stage3 exact parameter-support reconstruction; no proof imports."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent
assert hashlib.sha256((HERE/'source_stage2_v2.py').read_bytes()).hexdigest()=='0b1f7fc7016fac326288b59544018db71cdfcef37fcd0f3a522b46d6410d60f2'
from source_stage2_v2 import read_source as previous_source

def read_source():
 start=time.monotonic();data,keys,prior=previous_source();tt=data['terms'];roots=data['roots'];false=tt.index(['NUM',1])
 def im(j):assert tt[j][0]=='I';return tt[j][1:]
 def q(j,n):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',n];return tt[j][2]
 a,b=roots['Gamma0Stage3Source'],roots['Gamma0Stage3Target'];d12,body=im(q(a,12));well20_12,o2=im(body)
 assert o2==roots['Gamma0Stage2Target']and well20_12==roots['Gamma0SourceParameterGuard']
 _,original=im(q(roots['Gamma0Source'],20));od12,original=im(q(original,12));owell,_=im(original)
 assert d12==od12 and well20_12==owell
 @lru_cache(None)
 def parse(j):
  r=tt[j]
  if r[0]=='NUM':assert j==false;return ('F',)
  if r[0]=='R':return ('R',tt[r[1]][1],tt[r[2]][1])
  if r[0]=='I':return ('I',parse(r[1]),parse(r[2]))
  assert r[0]=='Q';return ('Q',tt[r[1]][1],parse(r[2]))
 @lru_cache(None)
 def free(x):
  if x[0]=='F':return frozenset()
  if x[0]=='R':return frozenset(x[1:])
  if x[0]=='I':return free(x[1])|free(x[2])
  return free(x[2])-{x[1]}
 @lru_cache(None)
 def labels(x):
  if x[0]=='F':return frozenset()
  if x[0]=='R':return frozenset(x[1:])
  if x[0]=='I':return labels(x[1])|labels(x[2])
  return labels(x[2])|{x[1]}
 @lru_cache(None)
 def sub(x,v,w):
  if v not in free(x):return x
  if x[0]=='R':return ('R',*(w if z==v else z for z in x[1:]))
  if x[0]=='I':return ('I',sub(x[1],v,w),sub(x[2],v,w))
  assert x[0]=='Q'and x[1]not in(v,w);return ('Q',x[1],sub(x[2],v,w))
 aa,bb=parse(a),parse(b);assert aa[:2]==('Q',12)and bb[:2]==('Q',21)
 assert 21 not in labels(aa[2])and bb[2]==sub(aa[2],12,21)
 assert 12 not in free(parse(o2))and sub(parse(o2),12,21)==parse(o2)
 _,bbody=im(q(b,21));_,bo2=im(bbody);assert bo2==o2
 assert free(aa)==free(bb)=={1,17,20}
 keys=keys+['Gamma0Stage3Source','Gamma0Stage3Target','Gamma0Stage3RequiredArrow'];assert parse(roots['Gamma0Stage3RequiredArrow'])==('I',aa,bb)
 prior={'source_pins':prior['source_pins'],'source_positions':prior['source_positions'],'earlier_stage_source_checks':prior}
 prior.update(stage=3,free_labels=[1,17,20],fresh21_absent_from_A3=True,output_O2_literal=True,parameter_support_changed=[12,21],previous_source_reader_sha256=hashlib.sha256((HERE/'source_stage2_v2.py').read_bytes()).hexdigest(),seconds=time.monotonic()-start)
 return data,keys,prior
if __name__=='__main__':
 data,keys,r=read_source();(HERE/'stage3-source-preflight-v2.json').open('x',encoding='utf-8').write(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
