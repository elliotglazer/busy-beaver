from pathlib import Path
import sys,json,itertools,time,hashlib
import baseline as e
from pa_word_dp import optimize
from permute_heads import subst,perms
HERE=Path(__file__).parent
spans=[(1085,1381),(1381,1677),(1908,2258)]
def swap(f):assert f[0]=='I'and f[2][0]=='I';return e.I(f[2][1],e.I(f[1],f[2][2]))
def run(base):
 tree=e.s.tree(json.loads(base.read_text()));results=[];cands=[];started=time.monotonic()
 for head,(lo,hi)in enumerate(spans):
  ff,_=e.parse(tree,lo,hi);ast=ff[0][0];assert len(ff)==1
  for pi,perm in enumerate(perms):
   target=subst(swap(ast),pi);tokens=e.postfix(target);first=tokens[0]
   tokens=('Z','L'+first)+tokens[1:]if first in('a','b','c')else tokens
   t=optimize(tree,lo,hi,tokens,width=2);a,_=e.parse(t,lo,hi);assert len(a)==1 and a[0][0]==target
   rr=e.s.sites(t);cfg=e.s.graph_intervals(rr);old=e.s.graph_intervals(e.s.sites(tree));assert len(rr)==len(e.s.sites(tree))
   for i,(x,y)in enumerate(zip(cfg,old)):
    if i<lo or hi<=i:assert x==y,(i,head)
   metric=e.s.metrics(t);info={'base':base.name,'head':[3,4,6][head],'permutation':''.join(perm),'metrics':metric,'target':target};results.append(info)
   if metric['dag_nodes']<=196 and metric['maximum_zero_run']<=6:
    raw=e.s.compact(rr);name=base.stem+f'-exchange{[3,4,6][head]}-'+''.join(perm)+'.json';(HERE/name).write_bytes(raw);info['file']=name;info['sha256']=hashlib.sha256(raw).hexdigest();cands.append((metric['dag_nodes'],t,info))
   print(base.stem,[3,4,6][head],''.join(perm),metric['dag_nodes'],metric['maximum_zero_run'],flush=True)
 return results,cands,time.monotonic()-started

def main():
 results=[];elapsed=0
 for name in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
  rs,cs,dt=run(HERE/name);results+=rs;elapsed+=dt
 r={'seconds':elapsed,'results':results,'scope':'Exact source AST, macro-word/CFG and outside edge checks. Requires propositional antecedent-exchange adapter under original logical calculus; no new physical-machine correctness claim.'};(HERE/'exchange-heads-result.json').write_text(json.dumps(r,indent=2)+'\n');print('seconds',elapsed,'best',min(x['metrics']['dag_nodes']for x in results))
if __name__=='__main__':main()
