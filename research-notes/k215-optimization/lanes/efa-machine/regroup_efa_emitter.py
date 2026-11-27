"""Tiny finite reassociation comparison; no dynamic-programming search."""
from pathlib import Path
import json
import price_efa_horn as q

if __name__=='__main__':
    original=q.mac.copy(); results=[]; candidates=[]
    for constants in ('serial','balanced','four_stride'):
        q.mac.update(original)
        for n in (1,5,9,13,17,21,25):
            if constants=='balanced':q.mac[str(n)]=(q.enc.mac['Z'],q.balance([q.inc]*n))
            if constants=='four_stride':
                one=(q.enc.mac['Z'],q.inc)
                q.mac[str(n)]=one if n==1 else (one,q.balance([q.four]*((n-1)//4)))
        groups=[[q.mac[t] for t in q.tokens(ax)] for ax in q.axes]
        flat=sum(groups,[])
        shapes={'balanced_flat':q.balance(flat),'serial_flat':q.sp.serial(flat),
                'balanced_axioms':q.balance([q.balance(g) for g in groups]),
                'serial_axioms':q.sp.serial([q.sp.serial(g) for g in groups])}
        for shape,tree in shapes.items():
            info={'constants':constants,'shape':shape,**q.s.metrics(tree)}
            results.append(info);candidates.append((info,tree))
    best,tree=min(candidates,key=lambda z:(z[0]['dag_nodes'],z[0]['maximum_zero_run']))
    assert q.enc.flat(tree)==q.enc.flat(candidates[0][1])
    assert q.s.graph_intervals(q.s.sites(tree))==q.s.graph_intervals(q.s.sites(candidates[0][1]))
    assert q.s.boundary(tree)==(0,0,False)
    out={'status':'EMITTER_ONLY_NOT_A_TM','variants':results,'best':best,
         'scope':'Same exact expanded instruction word; finite tree regrouping only'}
    path=Path(__file__).parent
    (path/'efa-emitter-reassociation.json').write_text(json.dumps(out,indent=2)+'\n')
    (path/'efa-emitter-reassociated-source.json').write_text(json.dumps(q.s.sites(tree),separators=(',',':'))+'\n')
    print(json.dumps(out))

