from pathlib import Path
import json,time,hashlib
import baseline as e
from pa_word_dp import optimize
from permute_heads import subst,perms
HERE=Path(__file__).parent
I,Q,N=e.I,e.Q,e.Nn
forms={'control':I(N(Q('b',N(Q('b','a')))),'a'),'contra':I(N('a'),Q('b',N(Q('b','a')))),'dual':I('a',Q('b',N(Q('b',N('a')))))}

def main():
 start=time.monotonic();records=[]
 for base in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
  tree=e.s.tree(json.loads((HERE/base).read_text()));old=e.s.graph_intervals(e.s.sites(tree));lo,hi=503,786
  f,_=e.parse(tree,lo,hi);assert len(f)==1 and f[0][0]==forms['control']
  for name,f in forms.items():
   for pi,perm in enumerate(perms if name!='control'else perms[:1]):
    target=subst(f,pi);tokens=e.postfix(target);first=tokens[0]
    tokens=('Z','L'+first)+tokens[1:]if first in('a','b','c')else tokens
    t=optimize(tree,lo,hi,tokens,width=3);actual,_=e.parse(t,lo,hi);assert len(actual)==1 and actual[0][0]==target
    rows=e.s.sites(t);g=e.s.graph_intervals(rows);assert len(g)==len(old)
    for i,(a,b)in enumerate(zip(old,g)):
     if i<lo or hi<=i:assert a==b
    m=e.s.metrics(t);r={'base':base,'name':name,'permutation':''.join(perm),'metrics':m,'ast':target};records.append(r)
    if m['dag_nodes']<=201:
     raw=e.s.compact(rows);out=Path(base).stem+'-h1-'+name+'-'+''.join(perm)+'.json';(HERE/out).write_bytes(raw);r['file']=out;r['sha256']=hashlib.sha256(raw).hexdigest()
    print(base,name,''.join(perm),m['dag_nodes'],m['maximum_zero_run'],flush=True)
 result={'seconds':time.monotonic()-start,'records':records,'scope':'Exact source AST and CFG outside head1. Contra uses classical contraposition+DNE; dual additionally reindexes formula argument by negation. No physicalmachine correctness claim.'};(HERE/'head1-duals-result.json').write_text(json.dumps(result,indent=2)+'\n');print('seconds',result['seconds'])
if __name__=='__main__':main()
