from functools import lru_cache
import encoding_experiment as e
import time
s,sp=e.s,e.sp

def optimize(tree,lo,hi,tokens,width=2,zero_bound=6):
 started=time.monotonic();N=[];ix={};masks=[]
 def leaf(q):return isinstance(N[q][0],str)
 def intern(x):
  if x in ix:return ix[x]
  q=len(N)
  if q>35000:raise RuntimeError('DP bounded node cap reached')
  ix[x]=q;N.append(x);masks.append((1<<q) if isinstance(x[0],str) else masks[x[0]]|masks[x[1]]|(1<<q));return q
 def convert(t):return intern(t if s.leaf(t) else tuple(map(convert,t)))
 old=convert(tree)
 @lru_cache(None)
 def expand(q):return N[q] if leaf(q) else tuple(map(expand,N[q]))
 @lru_cache(None)
 def flat(q):return (N[q],) if leaf(q) else flat(N[q][0])+flat(N[q][1])
 @lru_cache(None)
 def measures(q):
  if leaf(q):return (0,0,1,0)
  a,b=map(measures,N[q]);lead=1+a[0];return lead,max(lead,a[1],b[1]),a[2]+b[2],1+max(a[3],b[3])
 @lru_cache(None)
 def cd2info(q):
  if leaf(q):return (0 if N[q]==('CD',2)else None),0
  a,b=map(cd2info,N[q]);head=None if a[0]is None else a[0]+1
  return head,max(a[1],b[1],head or 0)
 fixed=0
 def outside(q,i=0):
  nonlocal fixed
  j=i+len(flat(q))
  if j<=lo or i>=hi:fixed|=masks[q];return
  if not leaf(q):outside(N[q][0],i);outside(N[q][1],i+len(flat(N[q][0])))
 outside(old);mac={k:convert(v) for k,v in e.mac.items()};segments={}
 for q in range(len(N)):
  if s.boundary(expand(q))==(0,0,False):segments.setdefault(flat(q),[]).append(q)
 n=len(tokens);words=[flat(mac[x]) for x in tokens];D={}
 for length in range(1,n+1):
  if time.monotonic()-started>35:raise RuntimeError('DP 35-second cap reached')
  for i in range(n-length+1):
   j=i+length;word=sum(words[i:j],());cands={}
   for q in segments.get(word,[]):
    lead,zero,leaves,depth=measures(q)
    if zero<=zero_bound and cd2info(q)[1]<=5:cands[('old',q)]=((masks[q]&~fixed).bit_count(),depth,lead,zero,masks[q],q)
   if length==1:
    q=mac[tokens[i]];lead,zero,leaves,depth=measures(q)
    if zero<=zero_bound and cd2info(q)[1]<=5:cands[('old',q)]=((masks[q]&~fixed).bit_count(),depth,lead,zero,masks[q],q)
   for k in range(i+1,j):
    for a in D.get((i,k),[]):
     for b in D.get((k,j),[]):
      ma,mb=measures(a),measures(b);lead=1+ma[0];zero=max(lead,ma[1],mb[1])
      if zero>zero_bound:continue
      ca,cb=cd2info(a),cd2info(b)
      if max(ca[1],cb[1],0 if ca[0]is None else ca[0]+1)>5:continue
      depth=1+max(ma[3],mb[3]);pair=(a,b);q=ix.get(pair);mask=masks[a]|masks[b]
      if q is not None:mask=masks[q];cost=(mask&~fixed).bit_count()
      else:cost=(mask&~fixed).bit_count()+1
      cands[pair]=(cost,depth,lead,zero,mask,q)
   ranked=sorted(cands.items(),key=lambda x:x[1][:4]);kept=[];counts={}
   for pair,v in ranked:
    lead=v[2]
    if counts.get(lead,0)>=width:continue
    q=v[5]
    if q is None:q=intern(pair)
    if q not in kept:kept.append(q);counts[lead]=counts.get(lead,0)+1
   D[i,j]=kept
 canonical=sp.serial([e.mac[x] for x in tokens]);expected=s.graph_intervals(s.sites(canonical));options=[]
 for q in D.get((0,n),[]):
  replacement=expand(q)
  assert flat(q)==e.flat(canonical)
  if s.graph_intervals(s.sites(replacement))!=expected:continue
  new=sp.apply_closed_splices(tree,{(lo,hi):replacement});rows=s.sites(new);metric=s.metrics(new)
  # Prefer the full six-zero bound; retain unresolved outer-context shapes for later regrouping.
  assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
  if any(op=='CD' and arg==2 and path.endswith('000000')for path,op,arg in rows):continue
  options.append(((metric['maximum_zero_run']>zero_bound,metric['dag_nodes'],metric['maximum_depth']),new))
 if not options:raise ValueError('No valid DP output')
 return min(options,key=lambda x:x[0])[1]
