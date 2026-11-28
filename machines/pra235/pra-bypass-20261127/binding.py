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
 family=sys.argv[1];n=int(sys.argv[2]);prefix=family+'-'+str(n)
 src=read_json(here/(prefix+'.sites.json'));ancestor=read_json(here.parent/'pra243'/'native'/'source.sites.json')
 before=parse((frozen/'edited-native.tm').read_text());old=dict(before)
 rec=read_json(here/(prefix+'.json'))
 for q,b,w,d,t in rec['changes']:old[q,b]=(w,d,t)
 dfile=here/('pra'+str(n)+'.tm');dense=parse(dfile.read_text());ok=check(ancestor,src,before,old,dense,n)
 ok.update(table_sha256=sha(dfile),sites_sha256=sha(here/(prefix+'.sites.json')),edits=rec['changes'])
 # Redirect the actual unique literal halt edge to an ordinary working state.
 bad=dict(dense);halt=[k for k,r in dense.items()if r[-1]==n];assert len(halt)==1
 k=halt[0];w,d,t=bad[k];bad[k]=(w,d,0)
 try:check_map(n,old,bad)
 except AssertionError as exc:assert str(exc)=='target row differs'
 else:raise AssertionError('halt mutation accepted')
 sx=[r.copy()for r in src];j=next(i for i,r in enumerate(sx)if r[1]=='CI');sx[j][2]=(sx[j][2]+1)%9
 try:check(ancestor,sx,before,old,dense,n)
 except AssertionError as exc:assert str(exc)=='source control graph differs'
 else:raise AssertionError('source register corruption accepted')
 ok['negative']={'halt_redirect_native_equivalence':k,'incorrect_increment_register':j}
 (here/('pra'+str(n)+'.binding.json')).write_text(json.dumps(ok,indent=2)+'\n')
 print(json.dumps(ok),flush=True)
