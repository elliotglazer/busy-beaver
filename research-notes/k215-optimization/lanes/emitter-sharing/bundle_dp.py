from pathlib import Path
import sys,json,time,hashlib
from functools import lru_cache
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
s,sp=e.s,e.sp
N=[];ix={};masks=[]
def leaf(q):return isinstance(N[q][0],str)
def intern(x):
 if x in ix:return ix[x]
 q=len(N);ix[x]=q;N.append(x);masks.append((1<<q) if isinstance(x[0],str) else masks[x[0]]|masks[x[1]]|(1<<q));return q
def convert(t):return intern(t if s.leaf(t) else tuple(map(convert,t)))
old=convert(e.tree)
@lru_cache(None)
def expand(q):return N[q] if leaf(q) else tuple(map(expand,N[q]))
@lru_cache(None)
def flat(q):return (N[q],) if leaf(q) else flat(N[q][0])+flat(N[q][1])
@lru_cache(None)
def measures(q):
 if leaf(q):return (0,0,1,0)
 a,b=map(measures,N[q]);lead=1+a[0];return lead,max(lead,a[1],b[1]),a[2]+b[2],1+max(a[3],b[3])
@lru_cache(None)
def boundary(q):return s.boundary(expand(q))
lo,hi=2643,4556
fixed=0
def outside(q,i=0):
 global fixed
 j=i+len(flat(q))
 if j<=lo or i>=hi:fixed|=masks[q];return
 if not leaf(q):outside(N[q][0],i);outside(N[q][1],i+len(flat(N[q][0])))
outside(old)
oldbundle=e.parse(e.tokenize(lo,hi))[0]
def substitute(f):
 if f==e.nks('a','b','c'):return e.nks_minus('a','b','c')
 return f if isinstance(f,str) else (f[0],substitute(f[1]),substitute(f[2]))
tokens=e.postfix(substitute(oldbundle));n=len(tokens)
mac={k:convert(v)for k,v in e.mac.items()}
segments={}
for q in range(len(N)):
 if boundary(q)==(0,0,False):segments.setdefault(flat(q),[]).append(q)
words=[flat(mac[x])for x in tokens]
D={};choices=0;start=time.monotonic()
# Keep a few distinct shapes for each prefix-zero bound.
for length in range(1,n+1):
 for i in range(n-length+1):
  j=i+length;word=sum(words[i:j],());cands={}
  for q in segments.get(word,[]):
   lead,zero,leaves,depth=measures(q)
   if zero<=6:cands[('old',q)]=((masks[q]&~fixed).bit_count(),depth,lead,zero,masks[q],q)
  if length==1:
   q=mac[tokens[i]];lead,zero,leaves,depth=measures(q)
   if zero<=6:cands[('old',q)]=((masks[q]&~fixed).bit_count(),depth,lead,zero,masks[q],q)
  for k in range(i+1,j):
   for a in D.get((i,k),[]):
    for b in D.get((k,j),[]):
     ma,mb=measures(a),measures(b);lead=1+ma[0];zero=max(lead,ma[1],mb[1])
     if zero>6:continue
     depth=1+max(ma[3],mb[3]);pair=(a,b);q=ix.get(pair);mask=masks[a]|masks[b]
     if q is not None:mask=masks[q];cost=(mask&~fixed).bit_count()
     else:cost=(mask&~fixed).bit_count()+1
     cands[pair]=(cost,depth,lead,zero,mask,q);choices+=1
  ranked=sorted(cands.items(),key=lambda x:x[1][:4]);kept=[];counts={}
  for pair,v in ranked:
   lead=v[2]
   if counts.get(lead,0)>=3:continue
   q=v[5]
   if q is None:q=intern(pair)
   if q not in kept:kept.append(q);counts[lead]=counts.get(lead,0)+1
  D[i,j]=kept
canonical=sp.serial([e.mac[x]for x in tokens]);expected=s.graph_intervals(s.sites(canonical))
results=[]
for idx,q in enumerate(D.get((0,n),[])):
 replacement=expand(q);replrows=s.sites(replacement)
 if s.graph_intervals(replrows)!=expected:continue
 new=sp.apply_closed_splices(e.tree,{(lo,hi):replacement});rows=s.sites(new);metric=s.metrics(new)
 if metric['maximum_zero_run']>6:continue
 assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
 raw=s.compact(rows);name=f'bundle-dp-{idx}.json'
 results.append({'name':name,'metrics':metric,'sha256':hashlib.sha256(raw).hexdigest(),'node':q,'internal_cfg_equal_to_canonical_macros':True})
results.sort(key=lambda x:(x['metrics']['dag_nodes'],x['metrics']['maximum_depth']))
for row in results[:3]:
 q=row['node'];tree=sp.apply_closed_splices(e.tree,{(lo,hi):expand(q)});(HERE/row['name']).write_bytes(s.compact(s.sites(tree)))
report={'baseline':s.metrics(e.tree),'tokens':len(tokens),'choices_considered':choices,'interned_nodes':len(N),'seconds':time.monotonic()-start,'results':results,'scope':'New negative-matrix K schema; macro arithmetic contracts inherited but new schema proof and physical allocation still required.'}
(HERE/'bundle-dp-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

