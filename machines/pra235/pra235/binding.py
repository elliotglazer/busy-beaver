"""Independent source intervals and reachable literal-transition quotient.
Inputs use the frozen PRA241 representation and the additive optimization's literal files.
"""
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent;frozen=here.parent/'pra241'
read_json=lambda p:json.loads(p.read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def parse(text):
 out={}
 for line in text.splitlines():
  if not line or line.startswith('#'):continue
  q,b,w,d,t=line.split();q,b,w,t=map(int,(q,b,w,t));assert b in(0,1)and w in(0,1)and d in('R','L')and(q,b)not in out
  out[q,b]=(w,1 if d=='R'else -1,t)
 return out
def graph(rows):
 limits={};word=[]
 for i,(p,op,a)in enumerate(rows):
  assert p and set(p)<=set('01')
  word.append(p)
  for n in range(len(p)+1):
   k=p[:n]
   if k not in limits:limits[k]=[i,i]
   else:limits[k][1]=i
 assert word==sorted(set(word)) and all(not b.startswith(a)for a,b in zip(word,word[1:]))
 for p,(lo,hi)in limits.items():
  if lo==hi:assert p==word[lo]
  else:
   l,r=limits[p+'0'],limits[p+'1'];assert (l[0],l[1]+1,r[1])==(lo,r[0],hi)
 edges=[]
 for i,(p,op,k)in enumerate(rows):
  if op=='CI':dest=[i+1]
  elif op=='CH':dest=[]
  else:
   bit='1' if op=='CC' else '0';num=1 if op=='CD' else k
   positions=[j for j,b in enumerate(p)if b==bit];assert num>0 and len(positions)>=num
   prefix=p[:positions[-num]];lo,hi=limits[prefix]
   dest=[lo]if op=='CC'else [hi+1,i+1] if op=='CD'else[hi+1]
  assert all(0<=j<len(rows)for j in dest)
  edges.append([op,k,dest])
 return edges
def check_map(n,old,dense):
 assert set(dense)=={(q,b)for q in range(n)for b in(0,1)}
 m={74:0,254:n};queue=[74]
 for q in queue:
  for b in(0,1):
   ow,od,t=old[q,b];w,d,h=dense[m[q],b];assert(w,d)==(ow,od),'output row differs'
   if t in m:assert m[t]==h,'target row differs'
   else:assert t!=254 and 0<=h<n;m[t]=h;queue.append(t)
 assert len(set(m.values()))==n+1 and m[74]==0 and m[254]==n
 return m
def check(init_source,source,before,old,dense,n):
 e0=graph(init_source);e=graph(source);assert e0==e,'source control graph differs'
 assert source[50]==init_source[50] and source[10][1:] == ['CH',None]
 mp=check_map(n,old,dense)
 return {'states':n,'reachable_native_working':len(mp)-1,'unreachable_native_working':len(before)//2+1-len(mp),'dfa_classes':n,
         'ordinal_graph_sha256':hashlib.sha256(json.dumps(e,separators=(',',':')).encode()).hexdigest(),'source_sites':len(e),'branches':sum(len(row[-1])for row in e)}

if __name__=='__main__':
 load=read_json;get=lambda p:parse(p.read_text())
 src0=load(here.parent/'pra243'/'native'/'source.sites.json')
 src236=load(here.parent/'pra236'/'beam-236.sites.json');src=load(here/'body-0.sites.json')
 native241=get(here.parent/'pra241'/'edited-native.tm');tab=dict(native241);dense=get(here/'machine.tm')
 edits=load(here/'body-0.json')['changes']
 for q,b,w,d,t in edits:tab[q,b]=w,d,t
 assert graph(src)==graph(src236)==graph(src0)
 n=235;mp=check_map(n,tab,dense)
 want=set(load(here.parent/'pra243'/'native'/'startup.json')['complete_frame']['relative_ones'])
 q,dq,h=74,0,0;ones=set();old_stop=None;earliest=None
 for t in range(128813):
  if q==84 and len(ones)==len(want) and {x-h for x in ones}==want and earliest is None:earliest=t
  if t==128704:old_stop=[q,dq,h,len(ones)]
  if t==128812:break
  bit=int(h in ones);w,move,q=tab[q,bit];dw,dm,dq=dense[dq,bit];assert (w,move,mp[q])==(dw,dm,dq)
  if w:ones.add(h)
  else:ones.discard(h)
  h+=move
 assert earliest==128812 and q==84 and h==-2 and len(ones)==133 and {x-h for x in ones}==want
 assert src[50]==src236[50]==src0[50]
 # A physically bad accepting row is rejected by the square regardless of the table's hash.
 acc=[k for k,v in dense.items()if v[-1]==235];assert len(acc)==1
 q0,b0=acc[0];w,d,_=dense[q0,b0];bad=dict(dense);bad[q0,b0]=(w,d,0)
 try:check_map(n,tab,bad)
 except AssertionError as err:assert str(err)=='target row differs'
 else:raise AssertionError('bad halt row accepted')
 j=next(i for i,r in enumerate(src)if r[1]=='CI');badsrc=[r.copy()for r in src];badsrc[j][2]=(badsrc[j][2]+1)%9
 assert graph(badsrc)!=graph(src0)
 rec=dict(states=235,reachable_sparse_working=len(mp)-1,source_sites=len(src),outgoing=sum(len(r[-1])for r in graph(src)),changed_addresses=sum(a[0]!=b[0]for a,b in zip(src,src236)),duration=128812,old_stop_native_dense_head_ones=old_stop,entry=[q,dq,h,len(ones)],earliest_exact_root=earliest,halt_row=acc[0],negative_wrong_register=j,table_sha256=sha(here/'machine.tm'),sites_sha256=sha(here/'body-0.sites.json'))
 assert read_json(here/'binding235.json')==json.loads(json.dumps(rec));print(json.dumps(rec))