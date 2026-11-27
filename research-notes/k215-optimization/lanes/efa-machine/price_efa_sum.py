"""Bounded pricing and intended-model tests of the running-sum candidate."""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
import json,types
import efa_sum as h
import efa_machine as m
s,q,sp=m.s,m.q,m.sp

symbol=dict(h.__dict__)
symbol.update(C=lambda a,b:('C',a,b),P=lambda a,b:('P',a,b),SUM=lambda a,b:('BR',a,b),
              Z='0',S='1',L='5',R='9',ADD='13',SUB='17',EXP='21')
symbol['I']=symbol['P']('5','9');symbol['B']=symbol['P']('0',symbol['I'])
symbol['T']=symbol['P'](symbol['C']('1','5'),'9')
symbol['D']=lambda f:('P','5',('P',f,'9'))
symbol['E']=lambda a,b:('E',a,b);symbol['Imp']=lambda a,b:('I',a,b)
symbol['equation']=types.FunctionType(h.equation.__code__,symbol)
ax=types.FunctionType(h.axiom.__code__,symbol)
axes=[ax(i,'a','b','c') for i in range(20)]

@lru_cache(maxsize=32768)
def ev(f,x):
    if f==0:return 0
    if f%4==1:
        if f==h.S:return x+1
        if f==h.EXP:
            assert x<128
            return 2**x
        a,b=h.unpair(x)
        if f==h.L:return a
        if f==h.R:return b
        if f==h.ADD:return a+b
        if f==h.SUB:return max(a-b,0)
        return 0
    a,b=h.unpair(f//4)
    if f%4==0:return ev(a,ev(b,x))
    if f%4==3:return h.pair(ev(a,x),ev(b,x))
    n,p=h.unpair(x)
    assert n<100
    return ev(a,p)+sum(ev(b,h.pair(i,p)) for i in range(n))


def main():
    cases=0
    for a in (h.Z,h.S,h.L,h.R):
        for b in (h.Z,h.S,h.L,h.R):
            for c in (h.Z,h.S,h.L,h.R):
                for i in range(15):
                    l,r=h.equation(i,a,b,c)
                    for x in range(12):
                        assert ev(l,x)==ev(r,x),(i,a,b,c,x)
                        cases+=1
    groups=[[m.mac[t] for t in q.tokens(formula)] for formula in axes]
    shapes={'balanced_flat':q.balance(sum(groups,[])),
            'balanced_axioms':q.balance([q.balance(g) for g in groups]),
            'serial_flat':sp.serial(sum(groups,[])),
            'serial_axioms':sp.serial([sp.serial(g) for g in groups])}
    variants=[];trees={}
    for name,emitter in shapes.items():
        tree=m.build(emitter);trees[name]=tree
        variants.append({'shape':name,'source_metrics':s.metrics(tree),'emitter_metrics':s.metrics(emitter)})
    valid=[v for v in variants if v['source_metrics']['maximum_zero_run']<=6]
    best=min(valid,key=lambda v:v['source_metrics']['dag_nodes'])
    tree=trees[best['shape']];rows=s.sites(tree);cfg,checks=s.graph_arithmetic(rows)
    assert cfg==s.graph_intervals(rows)
    raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii')
    out={'status':'RUNNING_SUM_CANDIDATE_SOURCE','templates':20,'constants':7,
         'proof_rules':['AX','MP'],'goal29':True,'intended_model_cases':cases,
         'variants':variants,'best_zero6':best,'source_sha256':sha256(raw).hexdigest(),
         'independent_CFG_checks':checks,'reverse_EFA_proof':'OPEN',
         'literal_binary_TM':False,'state_count':None}
    here=Path(__file__).parent
    (here/'efa-sum.sites.json').write_bytes(raw)
    (here/'efa-sum-build.json').write_text(json.dumps(out,indent=2)+'\n')
    (here/'efa-sum-formulas.json').write_text(json.dumps(axes,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':main()
