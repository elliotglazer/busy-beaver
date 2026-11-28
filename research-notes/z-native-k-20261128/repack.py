from context import *
from pack import fold as pack
from multicut import emit
from candidates import gate
import json,sys
from pathlib import Path

def run(m,tries):
    p=Path(__file__).resolve().parent/'runs'
    allruns=[json.loads(f.read_bytes()) for f in p.glob(m+'-*.json')]
    best=min((z for z in allruns if z['mode']==m),key=lambda z:(z['states'],z['raw']))
    raw,e=emit(assemble(gate(m)),best['cuts'],best['layout'])
    windows,arms=replay(raw,e);mask=live_arms(raw,arms,blank(raw))
    for seed in range(tries):
        data,proj=pack(raw,mask,seed)
        n=len(data.splitlines())//2
        if n>=best['states']:continue
        best=dict(best,states=n,fold=seed,packing='recursive',sha256=digest(data))
        (p/(m+'-packed.json')).write_text(json.dumps(best,indent=2))
    print(m,best['states'],best['native_ops'],flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
