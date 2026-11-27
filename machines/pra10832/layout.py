"""Price physical layouts with identical abstract stacks; output best tested layout."""
import hashlib,json
from pathlib import Path
import build
import stack_program as sp

def generate():
    num,src,start,_,_=sp.make()
    nodes,c=build.shrink_stack(src)
    counts=[0]*num
    for row in nodes:
        if row[0]!='halt': counts[row[1]]+=1 if row[0]=='push' else 2
    layouts=[list(range(num)),sorted(range(num),key=lambda i:-counts[i])]
    # E and G contain the terms of far more hard-wired template writes than trials.
    # Price local alternatives with the two leading operands exchanged.
    x=layouts[-1].copy();x[:2]=x[:2][::-1];layouts.append(x)
    metrics=[]
    best=None
    for layout in layouts:
        remap={s:i for i,s in enumerate(layout)}
        out=[(r[0],remap[r[1]],*r[2:]) if len(r)>1 else r for r in nodes]
        table=build.physical(num,out,c[start])
        metrics.append({'order':layout,'states':len(table)})
        if best is None or len(table)<len(best[0]): best=(table,layout)
    return num,src,nodes,c,start,metrics,best

def main():
    here=Path(__file__).resolve().parent
    num,src,nodes,c,start,metrics,(table,layout)=generate()
    result={'layouts':metrics,'best_layout':layout,'states':len(table),
            'sha256':build.write(here/'ordinary-layout.tm',table)}
    (here/'layout.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
    print(json.dumps(result))
if __name__=='__main__': main()
