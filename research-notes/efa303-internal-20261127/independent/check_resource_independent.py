"""Independent arithmetic/macro and table-binding checks. No universal theorem inferred from samples."""
from pathlib import Path
import json,hashlib,itertools,math
P=Path(__file__).resolve().parent
D=P/'source-copy'
pins=json.loads((D/'SHA256SUMS.json').read_text())
for n,h in pins.items():
 b=(D/n).read_bytes()
 assert len(b)==h['bytes'] and hashlib.sha256(b).hexdigest()==h['sha256'],n
rows=json.loads((D/'inputs/efa19-identity25.sites.json').read_text())
paths=[r[0] for r in rows]
def branch(p,bit,depth):
 indices=[j for j,b in enumerate(p) if b==bit]
 assert len(indices)>=depth
 prefix=p[:indices[-depth]]
 members=[i for i,s in enumerate(paths) if s.startswith(prefix)]
 return members[0] if bit=='1' else members[-1]+1
g=[]
for i,(p,op,arg) in enumerate(rows):
 g.append((i+1,) if op=='CI' else (branch(p,'0',1),i+1) if op=='CD' else (branch(p,'0',arg),) if op=='CB' else (branch(p,'1',arg),) if op=='CC' else ())
assert all(all(0<=j<len(rows) for j in e) for e in g)
contracts=json.loads((D/'inputs/runtime-source-contracts.json').read_text())['records']
for i,b,target,*rest in contracts:
 assert target==(-1 if rows[i][1]=='CH' else g[i][0 if b==1 else -1])
maxima=[max(r[-1][k] for r in contracts) for k in range(13)]
assert maxima==[8,652,4,2,4,4,4,4,4,4,4,4,0]
def table(file):
 ans={}
 for line in (D/'inputs'/file).read_text().splitlines():
  if line.startswith('#'):continue
  q,b,w,d,z=line.split();q,b,w,z=map(int,(q,b,w,z))
  assert (q,b) not in ans and b in(0,1) and w in(0,1) and d in('L','R')
  ans[q,b]=(w,d,z)
 return ans
native,dense=table('machine.native.tm'),table('machine.tm')
working=sorted(set(q for q,b in native))
labels=[74]+[q for q in working if q!=74]+[254]
assert len(working)==303 and len(labels)==304 and len(set(labels))==304
assert set(dense)==set(itertools.product(range(303),range(2)))
for (q,b),(w,d,z) in dense.items():assert native[labels[q],b]==(w,d,labels[z])
ax=json.loads((D/'inputs/ax-current-source-check.json').read_text())
blocks=ax['macro_blocks'];assert len(blocks)==1031
assert blocks[0][1]==50 and blocks[-1][2]==6359
assert all(a[2]==b[1] for a,b in zip(blocks,blocks[1:]))
refs={};counts={}
for name,lo,hi in blocks:
 signature=[(rows[i][1],rows[i][2] if rows[i][1] in('CI','CD') else None,tuple(j-lo for j in g[i])) for i in range(lo,hi)]
 counts[name]=counts.get(name,0)+1
 if name in refs:assert signature==refs[name][2]
 else:refs[name]=(lo,hi,signature)
def run(name,v):
 lo,hi,_=refs[name];q=lo;s=0;peak=max(v)
 while q!=hi:
  assert lo<=q<hi and s<1000000
  op,a=rows[q][1:]
  if op=='CI':v[a]+=1;q=g[q][0]
  elif op=='CD':
   positive=v[a]>0
   if positive:v[a]-=1
   q=g[q][int(positive)]
  else:q=g[q][0]
  s+=1;peak=max(peak,*v)
 return v,s,peak
def pair(a,b):return (a+b)*(a+b+1)//2+b
def dec(z):
 k=(math.isqrt(8*z+1)-1)//2
 b=z-k*(k+1)//2
 return k-b,b
checks=0
for name in refs:
 for t in range(17):
  for w in range(17):
   v=[3,t,w,5,7,11,0,0,13];old=v.copy();y=max(v)
   out,s,peak=run(name,v)
   assert max(s,peak)<=65536*(y+1)**4
   if name=='push':expected=old.copy();expected[1]=0;expected[2]=pair(t,w)
   elif name=='cons':expected=old.copy();a,b=dec(w);expected[1]=4*pair(a,t);expected[2]=b
   elif name=='incT':expected=old.copy();expected[1]+=1
   elif name.startswith('copy'):
    expected=old.copy();expected[1]+=old[{'A':3,'D':4,'H':5}[name[-1]]]
   else:
    expected=old.copy();a,b=dec(old[8]);expected[8]=b;expected[4 if name=='readD' else 5]+=a
   assert out==expected,(name,old,out,expected)
   checks+=1
aliasChecks=0
for length in range(7):
 for xs in itertools.product(range(3),repeat=length):
  w=0
  for x in reversed(xs):w=pair(x,w)
  for x in xs:
   a,w=dec(w);assert a==x
   aliasChecks+=1
  assert w==0
# The total physical coefficient calculation is exact algebra, independently recomputed.
uCoeff=maxima[0]+maxima[2]+10*maxima[3]+sum(maxima[4:])
constant=13*maxima[0]+maxima[1]+66*maxima[2]+57*maxima[3]
assert (uCoeff,constant)==(64,1134) # actual eight register coefficients, paper uses harmless nine
assert uCoeff<=68 and constant<=2048
out={'status':'PASS','dense_native_cases':len(dense),'source_edges':sum(map(len,g)),
'runtime_vectors':len(contracts),'duration_maxima':maxima,'exact_affine_substitution':[uCoeff,constant],
'macro_counts':counts,'exact_macro_cases':checks,'shadow_stack_alias_checks':aliasChecks,
'scope':'Finite exact binding/algebraic regressions. Universal loop and EFA proof assessed in the accompanying paper review.'}
(P/'independent-resource-checks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(out))
