"""Export pinned complete ZF207 decoder cases as finite tape scenarios."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent;old=root.parent
ns={'__file__':str(old/'complete_contexts.py')};exec((old/'complete_contexts.py').read_text(),ns)
setup=ns['ns'];region=setup['region'];cases=ns['cases'];native={int(k):v for k,v in json.loads((root/'pinned207-receipt.json').read_text())['native_to_dense'].items()}
table=[]
for q in range(207):
    n=next(k for k,v in native.items() if v==q)
    for b in [0,1]:
        w,d,z=setup['base'][n,b];table.append(4*native[z]+2*w+int(d==1))
def mask(t):
    n=sum(b<<(h+1) for h,b in t.items())
    return [n&0xffffffff,n>>32]
rr=[]
for ini,q,h,out,*_ in cases:
    rr.append([native[74],1,*mask(ini),native[q],h+1,*mask(out),0,max(ini)+2])
rr=list(map(list,{tuple(r) for r in rr}))
blocked=set(map(tuple,json.loads((root/'pinned207-engine-windows.json').read_text())['excluded']))
edit=[2*native[q]+b for q in region if q in native and q!=209 for b in (0,1) if (native[q],b) not in blocked]
out=dict(n=207,start=0,table=table,cases=rr,editable=sorted(edit))
(root/'zf-walk-deck.json').write_text(json.dumps(out,separators=(',',':')))
print(len(rr),len(edit))

