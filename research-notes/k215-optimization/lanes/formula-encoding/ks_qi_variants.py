import json,time,hashlib,gc
import ks_qi as k
from word_dp import optimize
from field_permutations import annotated
e=k.e;s=e.s;sp=e.sp

def main():
 results=[];best=None
 for neg in (False,True):
  for transpose in (False,True):
   for vfirst in (False,True):
    name=f"{'negative' if neg else 'positive'}-{'ba' if transpose else 'ab'}-{'Vfirst' if vfirst else 'QIfirst'}"
    a,b=('b','a') if transpose else ('a','b')
    qi=e.I(e.Q(a,b),e.Q(a,e.Q(a,b)))
    nks=e.nks_variant('a','b','c',True,True) if neg else e.nks('a','b','c')
    bundle=e.N(e.I(k.V,e.I(qi,nks))) if vfirst else e.N(e.I(qi,e.I(k.V,nks)))
    bt=e.postfix(bundle);first=bt[0];bt=('Z','L'+first)+bt[1:]
    start=time.monotonic();t=optimize(e.tree,2643,4556,bt,width=1);t=optimize(t,107,479,k.KSwords,width=2)
    rows=s.sites(t);kl=sum(len(e.flat(e.mac[x])) for x in k.KSwords);bl=sum(len(e.flat(e.mac[x])) for x in e.postfix(bundle));delta=kl-372
    got,_=annotated(135,107+kl,False,t);assert [f for f,_,_ in got]==[k.K,k.S]
    got,_=annotated(2643+delta,2643+delta+bl,False,t);assert len(got)==1 and got[0][0]==bundle
    count=k.outside_binding(t,kl,bl);raw=s.compact(rows);metric=s.metrics(t)
    record={'name':name,'metrics':metric,'sha256':hashlib.sha256(raw).hexdigest(),'outside_instructions_bound':count,'seconds':time.monotonic()-start,'bundle':bundle,'tokens':e.postfix(bundle)};results.append(record)
    score=(metric['dag_nodes'],metric['maximum_zero_run'],metric['maximum_depth'])
    if best is None or score<best[0]:best=(score,name,raw)
    print(name,metric,flush=True);gc.collect()
 (e.ROOT/'ks-qi-variants-result.json').write_text(json.dumps(results,indent=2)+'\n')
 (e.ROOT/'ks-qi-variants-best.json').write_bytes(best[2]);print('best',best[1],best[0],flush=True)
if __name__=='__main__':main()
