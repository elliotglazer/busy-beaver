"""Source-only stage2 reconstruction from the pinned raw Gamma0 ancestry."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent
assert hashlib.sha256((HERE/'source.py').read_bytes()).hexdigest()=='1c64a675b999972b6858d2c99e4a8eaef88014aabd03d58a6922a11bd1123035'
from source import read_source as stage1_source
def read_source():
 start=time.monotonic();data,keys,prior=stage1_source();tt=data['terms'];false=tt.index(['NUM',1]);roots=data['roots']
 def im(j):assert tt[j][0]=='I';return tt[j][1:]
 def neg(j):x,f=im(j);assert f==false;return x
 def both(j):x,y=im(neg(j));return x,neg(y)
 def ex(j,n):q=neg(j);assert tt[q][0]=='Q'and tt[tt[q][1]]==['NUM',n];return neg(tt[q][2])
 a,b=roots['Gamma0Stage2Source'],roots['Gamma0Stage2Target'];d27,inner23=both(ex(a,27));d22,body23=both(ex(b,22))
 assert inner23==roots['Gamma0Stage1Target'];s23,rest=both(ex(inner23,23));well27,f27=both(rest);t23,rest=both(ex(body23,23));well22,f22=both(rest)
 assert s23==t23==roots['Gamma0TargetOutputDomain']and well27==roots['Gamma0TargetOutputWell']and f27==roots['Gamma0FilterFixed27_20']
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
 def subst(x,v,w):
  if v not in free(x):return x
  if x[0]=='R':return ('R',*(w if z==v else z for z in x[1:]))
  if x[0]=='I':return ('I',subst(x[1],v,w),subst(x[2],v,w))
  assert x[0]=='Q'and x[1]not in(v,w);return ('Q',x[1],subst(x[2],v,w))
 aa,bb=parse(a),parse(b);assert aa[:1]==bb[:1]==('I',)and aa[2]==bb[2]==('F',)
 assert aa[1][:2]==('Q',27)and bb[1][:2]==('Q',22)and 22 not in labels(aa[1][2])
 assert bb[1][2]==subst(aa[1][2],27,22)and parse(f22)==subst(parse(f27),27,22)and parse(well22)==subst(parse(well27),27,22)and parse(d22)==subst(parse(d27),27,22)
 assert free(aa)==free(bb)=={1,17,20}
 keys=keys+['Gamma0Stage2Source','Gamma0Stage2Target','Gamma0Stage2RequiredArrow'];assert parse(roots['Gamma0Stage2RequiredArrow'])==('I',aa,bb)
 prior['stage1_full_filter_identical']=prior.pop('entire_filter_identical')
 prior.update(stage=2,free_labels=[1,17,20],support23_literal=True,filter_changed_only_at_output_row=[27,22],fresh22_absent_from_source_body=True,stage1_source_reader_sha256=hashlib.sha256((HERE/'source.py').read_bytes()).hexdigest(),seconds=time.monotonic()-start)
 return data,keys,prior
if __name__=='__main__':
 data,keys,r=read_source();(HERE/'stage2-source-preflight-v2.json').open('x',encoding='utf-8').write(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
