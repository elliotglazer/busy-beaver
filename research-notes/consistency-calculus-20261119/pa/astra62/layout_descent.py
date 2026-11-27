"""Bounded grammar sharing over the complete twelve-row emitter token word."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import random
from descent_price import descent_basis,required_macros,tokens,sp

HERE=Path(__file__).resolve().parent

class Grammar:
    def __init__(self):
        self.forms={}
        self.trees=[]
        self.costs=[]

    def intern(self,t):
        if t in self.forms:
            return self.forms[t]
        if sp.leaf(t):
            lead=zeros=depth=0
        else:
            l=self.intern(t[0])
            r=self.intern(t[1])
            lead,zeros,depth=self.join_cost(l,r)
        idx=len(self.trees)
        self.forms[t]=idx
        self.trees.append(t)
        self.costs.append((lead,zeros,depth))
        return idx

    def join_cost(self,l,r):
        a,b=self.costs[l],self.costs[r]
        lead=1+a[0]
        return lead,max(lead,a[1],b[1]),1+max(a[2],b[2])

def trial(rows,base,zero,rng):
    gram=Grammar()
    rng.shuffle(rows)
    word=[token for row in rows for token in row]
    constants=Counter(x for x in word if x not in base)
    alphabet=sorted(constants,key=lambda x:-(constants[x]+rng.uniform(-1.1,1.1)))
    macros=dict(base)
    for i,name in enumerate(alphabet):
        macros[name]=sp.serial([zero]+[('CI',1)]*(2*i+1))
    series=[gram.intern(macros[x]) for x in word]
    while len(series)>1:
        pairs=Counter(zip(series,series[1:]))
        options=[]
        for (l,r),n in pairs.items():
            lead,z,d=gram.join_cost(l,r)
            if lead>5 or z>6 or d>44:
                continue
            old=(gram.trees[l],gram.trees[r]) in gram.forms
            options.append(((n-1+int(old),-d*rng.uniform(.5,1.5),rng.random()),l,r))
        if not options:
            tail=series[-1]
            for left in reversed(series[:-1]):
                if gram.join_cost(left,tail)[2]>47:
                    return None
                tail=gram.intern((gram.trees[left],gram.trees[tail]))
            series=[tail]
            break
        _,l,r=max(options)
        new=gram.intern((gram.trees[l],gram.trees[r]))
        next_series=[]
        i=0
        while i<len(series):
            if i+1<len(series) and (series[i],series[i+1])==(l,r):
                next_series.append(new)
                i+=2
            else:
                next_series.append(series[i])
                i+=1
        series=next_series
    tree=gram.trees[series[0]]
    assert sp.boundary(tree)==(0,0,False)
    return tree,alphabet

if __name__=='__main__':
    rng=random.Random(19012026)
    basis=descent_basis()
    base,zero=required_macros()
    rows=[tokens(t) for t in basis.values()]
    best=None
    feasible=0
    for index in range(240):
        result=trial(rows,base,zero,rng)
        if result is None:
            continue
        feasible+=1
        tree,alphabet=result
        metrics=sp.metrics(tree)
        if best is not None and metrics['dag_nodes']>=best['dag_nodes']:
            continue
        raw=(json.dumps(sp.sites(tree),separators=(',',':'))+'\n').encode()
        best=dict(**metrics,alphabet=alphabet,trial=index,source_sha256=hashlib.sha256(raw).hexdigest(),
                  row_order=[next(k for k,t in basis.items() if tokens(t)==row) for row in rows])
        (HERE/'descent-layout.sites.json').write_bytes(raw)
    receipt=dict(seed=19012026,trials=240,feasible=feasible,best=best)
    (HERE/'descent-layout.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
