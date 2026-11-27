"""Compare complete bounded layouts for the single least-descent axiom."""
from pathlib import Path
import hashlib
import json
import random
from descent_price import k,descent_basis,price,required_macros,sp,tokens
import horn_source as h
from layout_descent import trial

HERE=Path(__file__).resolve().parent

def basis():
    rows=descent_basis()
    del rows['descent_previous'],rows['descent_universal']
    p,x='a','b'
    d=k.mu(p)
    rows['descent']=k.imp(k.app(p,'zero'),
                          k.imp(k.imp(k.app(p,d),k.app(p,k.suc(d))),k.app(p,x)))
    return rows

def direct_layout(rows):
    base,z=required_macros()
    rng=random.Random(19012026)
    words=[tokens(t) for t in rows.values()]
    best=None
    for i in range(240):
        r=trial(words,base,z,rng)
        if r is None:
            continue
        tree,alphabet=r
        metrics=sp.metrics(tree)
        score=(metrics['dag_nodes'],metrics['maximum_depth'])
        if best is None or score<best[0]:
            best=score,tree,alphabet,i,list(words)
    _,tree,alphabet,i,order=best
    return tree,dict(**sp.metrics(tree),alphabet=alphabet,trial=i,
                     order=[next(k for k,t in rows.items() if tokens(t)==w) for w in order])

def main():
    rows=basis()
    for t in rows.values():
        k.TypeCheck().formula(t,True)
    tree,direct=direct_layout(rows)
    raw=h.e.s.compact(h.e.s.sites(tree))
    direct['sha256']=hashlib.sha256(raw).hexdigest()
    (HERE/'merged-direct.sites.json').write_bytes(raw)
    horns=h.rows(rows)
    mac,codes=h.make_macros(horns)
    words={name:h.word(t) for name,t in horns.items()}
    rng=random.Random(191733)
    best=None
    for i in range(32):
        tree,order=h.layout(words.values(),mac,rng)
        score=(len(sp.nodes(tree)),sp.metrics(tree)['maximum_depth'])
        if best is None or score<best[0]:
            best=score,tree,order,i
    _,emit,order,i=best
    program=sp.apply_closed_splices(h.e.tree,{(503,2258):emit,(2258,3658):h.e.mac['Z']})
    raw=h.e.s.compact(h.e.s.sites(program))
    (HERE/'merged-horn.sites.json').write_bytes(raw)
    out=dict(row=rows['descent'],basis_count=len(rows),straight=price(rows),direct_layout=direct,
             horn_count=len(horns),horn_emit=sp.metrics(emit),whole_horn=sp.metrics(program),
             horn_sha256=hashlib.sha256(raw).hexdigest(),codes=codes,
             horn_order=[next(k for k,w in words.items() if w==v) for v in order],
             direct_trials=240,horn_trials=32)
    (HERE/'merged-descent.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ('straight','direct_layout','horn_emit','whole_horn','horn_sha256')}))

if __name__=='__main__':
    main()
