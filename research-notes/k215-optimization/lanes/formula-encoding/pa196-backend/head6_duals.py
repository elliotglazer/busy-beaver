from pathlib import Path
import json,time,hashlib
import baseline as e
from pa_word_dp import optimize
from permute_heads import subst,perms
HERE=Path(__file__).parent
I,Q,N=e.I,e.Q,e.Nn
P=Q('b','c');Q0=Q('b',I('c','a'));R=Q('b','a')
forms={'control':I(P,I(Q0,R)),'p_nr_nq':I(P,I(N(R),N(Q0))),'nr_p_nq':I(N(R),I(P,N(Q0))),'q_nr_np':I(Q0,I(N(R),N(P))),'nr_q_np':I(N(R),I(Q0,N(P)))}

def main():
 start=time.monotonic();records=[];base=HERE/'pa-round2-0-0-h5swap.json';tree=e.s.tree(json.loads(base.read_text()));old=e.s.graph_intervals(e.s.sites(tree));lo,hi=1908,2258
 for name,f in forms.items():
  for pi,perm in enumerate(perms if name!='control'else perms[:1]):
   target=subst(f,pi);tokens=e.postfix(target);length=sum(len(e.flat(e.mac[k]))for k in tokens);delta=length-(hi-lo);first=tokens[0]
   tokens=('Z','L'+first)+tokens[1:]if first in('a','b','c')else tokens
   t=optimize(tree,lo,hi,tokens,width=2);actual,_=e.parse(t,lo,hi+delta);assert len(actual)==1 and actual[0][0]==target
   rows=e.s.sites(t);g=e.s.graph_intervals(rows);assert len(g)==len(old)+delta
   def mapped(i):return i+delta if i>=hi else i
   def dest(i):
    if lo<=i<hi:assert i==lo
    return mapped(i)
   for i,(ef,ds)in enumerate(old):
    if i<lo or hi<=i:assert g[mapped(i)]==[ef,[dest(d)for d in ds]],i
   m=e.s.metrics(t);r={'name':name,'permutation':''.join(perm),'metrics':m,'ast':target,'length_change':delta};records.append(r)
   if m['dag_nodes']<=198 and m['maximum_zero_run']<=6:
    raw=e.s.compact(rows);out='pa-h6-'+name+'-'+''.join(perm)+'.json';(HERE/out).write_bytes(raw);r['file']=out;r['sha256']=hashlib.sha256(raw).hexdigest()
   print(name,''.join(perm),m['dag_nodes'],m['maximum_zero_run'],flush=True)
 result={'seconds':time.monotonic()-start,'records':records,'scope':'Exact source AST and all outsideinstruction/CFGoffsetchecks. Fouralteredpresentations are classical contrapositives of the original two-antecedent clause; no new physicalruntimeclaim.'};(HERE/'head6-duals-result.json').write_text(json.dumps(result,indent=2)+'\n');print('seconds',result['seconds'])
if __name__=='__main__':main()
