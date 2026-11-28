from context import *
from plans import plans
from multicut import emit
import json,sys,random
from pathlib import Path

def scan(mode,limit,tries,offset):
    from candidates import gate
    t=gate(mode);word=assemble(t);symbolic(word,t)
    choices=sorted(plans(word),key=lambda z:(z[0]+z[1],z[1]))
    # Sample different island alignments as well as the most native operations.
    rng=random.Random(offset)
    keep=choices[:limit//2]+rng.sample(choices[limit//2:],min(limit-limit//2,len(choices[limit//2:])))
    top=[];valid=0
    for _,_,cut in keep:
        for seed in range(offset,offset+tries):
            try:
                raw,_=emit(word,cut,seed,False);n=export(raw)[1]
            except (AssertionError,ValueError,StopIteration,IndexError):continue
            valid+=1;top.append((n,cut,seed))
    top.sort()
    print(mode,'plans',len(choices),'valid',valid,'untrimmed',top[0][0] if top else None,flush=True)
    out=Path(__file__).resolve().parent/'runs';out.mkdir(exist_ok=True)
    path=out/f'{mode}-{offset}-{limit}-{tries}.json'
    best=None
    for sz,cut,seed in top[:8]:
        try:
            raw,exp=emit(word,cut,seed)
            windows,arms=replay(raw,exp);steps=blank(raw);mask=live_arms(raw,arms,steps)
        except (RuntimeError,AssertionError,ValueError,IndexError) as error:
            print('replay rejected',repr(error)[:160]);continue
        for fuse in range(12):
            data,proj=fold(raw,mask,fuse);n=len(data.splitlines())//2
            if best is not None and best['states']<=n:continue
            best=dict(mode=mode,states=n,raw=sz,cuts=cut,layout=seed,fold=fuse,operations=len(word),native_ops=141-sum(j-i for i,j,_,_ in cut),windows=windows,sites=len(exp),covered=len(mask),startup=steps,sha256=digest(data))
            path.write_text(json.dumps(best,indent=2)+'\n',encoding='utf-8')
    print('best',best,flush=True)
if __name__=='__main__':scan(sys.argv[1],*map(int,sys.argv[2:]))
