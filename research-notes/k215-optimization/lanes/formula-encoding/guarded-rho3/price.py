from pathlib import Path
import sys,json,time,hashlib,itertools
HERE=Path(__file__).resolve().parent
PA=HERE.parent/'pa196-backend'
sys.path[:0]=[str(PA),str(HERE.parent/'conditional-pointed')]
import baseline as e
from pa_word_dp import optimize
from compile_k import safe
from price import mapped_binding
I,R,Q,N,E=e.I,e.R,e.Q,e.Nn,e.E
# Native PA membership R(container,element). This is K rho3 with equality-first
# antecedent, i.e. E(a,c) -> (b in a -> b in c).
def congruence(a,b,c):return I(E(a,c),I(R(a,b),R(c,b)))
def delta(a,b,c):return I(E(a,b),Q(c,E(a,b)))
def vacuity(a,b,c):return I(R(a,b),Q(c,R(a,b)))
def conj(x,y):return N(I(x,N(y)))
def bundle(order):
 terms={'C':congruence('a','b','c'),'D':delta('a','b','c'),'V':vacuity('a','b','c')}
 f=safe('a','b','c')
 for k in reversed(order):f=I(terms[k],f)
 return N(f)
def factored(order):
 a,b,c='a','b','c';A=R(a,b);B=I(E(a,c),R(c,b));D=Q(c,R(a,b))
 cv=I(A,conj(B,D)if order=='CV'else conj(D,B))
 return N(I(delta(a,b,c),I(cv,safe(a,b,c))))
def main():
 started=time.monotonic();reports=[]
 for base in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
  raw=(PA/base).read_bytes();tree=e.s.tree(json.loads(raw));g=e.s.graph_intervals(e.s.sites(tree))
  head,_=e.parse(tree,1085,1381);assert len(head)==1 and head[0][0]==I(R('a','b'),I(E('a','c'),R('c','b')))
  oldbundle,_=e.parse(tree,2258,4209);assert oldbundle[0][0]==N(I(delta('a','b','c'),I(vacuity('a','b','c'),safe('a','b','c'))))
  # Delete the complete, unrestricted native head3. The next head's first push
  # then pushes head2, exactly removing one intermediate AX stack entry.
  dropped=e.sp.apply_closed_splices(tree,{(1085,1381):None})
  gd=e.s.graph_intervals(e.s.sites(dropped));mapped_binding(g,gd,1085,1381,0)
  for name,f in [('plain-'+''.join(order),bundle(order)) for order in [('C','D','V'),('D','C','V'),('D','V','C')]]+[('factored-'+order,factored(order))for order in ['CV','VC']]:
   lo,hi=1962,3913;tokens=e.postfix(f);length=sum(len(e.flat(e.mac[x]))for x in tokens)
   first=tokens[0];tokens=('Z','L'+first)+tokens[1:]
   try:t=optimize(dropped,lo,hi,tokens,width=2)
   except (RuntimeError,ValueError)as ex:
    report={'base':base,'variant':name,'error':repr(ex)};reports.append(report);print(json.dumps(report),flush=True);continue
   sites=e.s.sites(t);gn=e.s.graph_intervals(sites);mapped_binding(gd,gn,lo,hi,length)
   parsed,_=e.parse(t,lo,lo+length);assert len(parsed)==1 and parsed[0][0]==f
   assert gn==e.s.graph_arithmetic(sites)[0]
   data=e.s.compact(sites);filename=Path(base).stem+'-'+name+'.json';(HERE/filename).write_bytes(data)
   report={'base':base,'base_sha256':hashlib.sha256(raw).hexdigest(),'variant':name,'file':filename,'sha256':hashlib.sha256(data).hexdigest(),'metrics':e.s.metrics(t),'old_bundle_primitives':1951,'new_bundle_primitives':length,'head_deleted_span':[1085,1381],'ast':f,'scope':'Exact source/CFG change. Guarded rho3 recovery is a separate syntactic proof obligation.'};reports.append(report);print(json.dumps(report),flush=True)
  if time.monotonic()-started>100:break
 (HERE/'price-result.json').write_text(json.dumps({'seconds':time.monotonic()-started,'reports':reports},indent=2)+'\n')
if __name__=='__main__':main()
