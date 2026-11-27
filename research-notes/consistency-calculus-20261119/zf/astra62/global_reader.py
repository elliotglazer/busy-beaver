from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'unary_price.py')};exec((root/'unary_price.py').read_text(encoding='utf-8-sig').split('seen=set();out=[]')[0],ns)
for k in ['s','tree','at','groups','base','rows']:globals()[k]=ns[k]
donor=next(t for t,qs in groups.items() if 149 in qs)
block=s.subtree(tree,'101010100011')
for kind in ['inner','normal','outer','tick']:
    T=dict(base); t=tree
    if kind in ('inner','tick'):
        if kind=='inner':q=85;n=block
        else:q=210;T[q,0]=(0,1,65);T[q,1]=(1,1,85);n=(('CI',4),block)
        T[124,0]=(0,1,q)
        for p in [p for p,q in at.items() if q==79]:t=s.replace(t,p,n)
    else:
        for row,v in list(T.items()):
            w,d,z=v
            if z==124 and (kind=='outer' or row[0] in (115,157)):T[row]=w,d,149
        for p in [p for p,q in at.items() if q==124]:t=s.replace(t,p,donor)
    states=set();todo=[0]
    while todo:
        q=todo.pop()
        if q in states or q==209:continue
        states.add(q);todo.extend(T[q,b][2] for b in [0,1])
    names={q:i for i,q in enumerate(sorted(states))};names[209]=len(states)
    lit=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[z]}\n' for(q,b),(w,d,z) in sorted(T.items()) if q in states)
    stem='global-reader-'+kind;nr=s.sites(t);assert s.graph_intervals(nr)==s.graph_arithmetic(nr)[0]
    (root/(stem+'.tm')).write_bytes(lit.encode());(root/(stem+'.sites.json')).write_bytes(s.compact(nr))
    m=dict(states=len(states),sha256=hashlib.sha256(lit.encode()).hexdigest(),source_sha256=hashlib.sha256((root/(stem+'.sites.json')).read_bytes()).hexdigest(),native_to_dense=names,decoder_entry=names[74],source_instructions=len(nr));(root/(stem+'-receipt.json')).write_text(json.dumps(m,indent=2))
    print(stem,m['states'])

