"""Hold all but one native patch fixed and test alternative layouts of that patch."""
from context import *
from candidates import gate
from multicut import emit
from pathlib import Path
import json,sys,random

def optimize(mode,start,tries):
    folder=Path(__file__).resolve().parent/'runs'
    prior=[json.loads(f.read_bytes()) for f in folder.glob(mode+'-*.json')]
    best=min((m for m in prior if m['mode']==mode),key=lambda m:m['states'])
    path=folder/f'{mode}-coord-{start}.json'
    word=assemble(gate(mode));cuts=best['cuts'];layout=best['layout']
    seeds=list(layout) if isinstance(layout,list) else [layout+i for i in range(len(cuts))]
    best=dict(best,layout=seeds);path.write_text(json.dumps(best,indent=2))
    rr=random.Random(start)
    order=list(range(len(cuts)));rr.shuffle(order)
    for idx in order:
        base=tuple(best['layout']);scores=[]
        for s in range(start,start+tries):
            cand=list(base);cand[idx]=s
            try:
                raw,_=emit(word,cuts,cand,False)
                scores.append((export(raw)[1],rr.random(),cand))
            except (AssertionError,ValueError,IndexError):continue
        valid=0
        for size,_,cand in sorted(scores):
            try:
                raw,e=emit(word,cuts,cand);windows,arms=replay(raw,e);boot=blank(raw);mask=live_arms(raw,arms,boot)
            except (ValueError,RuntimeError,AssertionError,IndexError):continue
            for seed in range(24):
                data,pr=fold(raw,mask,seed);n=len(data.splitlines())//2
                if (n,size)>= self_score(best):continue
                best=dict(best,states=n,raw=size,layout=list(cand),fold=seed,sha256=digest(data),sites=len(e),covered=len(mask),windows=windows,startup=boot)
                path.write_text(json.dumps(best,indent=2))
            valid+=1
            if valid==3:break
        print('patch',idx,'best',best['states'],flush=True)
    return best
def self_score(m):return m['states'],m['raw']
if __name__=='__main__':print(optimize(sys.argv[1],int(sys.argv[2]),int(sys.argv[3])))
