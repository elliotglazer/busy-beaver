from pathlib import Path
import sys,json,random,hashlib
out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent))
import independent_replay194 as r
r.SITES=json.loads((out/(sys.argv[2] if len(sys.argv)>2 else "../nf187-source/nf-surgical.sites.json")).read_bytes())
r.PC={p:i for i,(p,k,x) in enumerate(r.SITES)}
r.DEPTH=max(map(len,r.PC))
r.TABLE,r.INDEX,r.START=r.read_table(out/(sys.argv[1] if len(sys.argv)>1 else "nf-fused.tm"))
r.HALT=r.INDEX["halt"];r.ENTRY=r.INDEX["d:0"]
rng=random.Random(18720261119);ticks=0;cases=0
for i,(p,k,x) in enumerate(r.SITES):
    for j in range(24):
        regs=[j]*9 if j<3 else [rng.randrange(20) for _ in range(9)]
        if k=="CD" and j>=3:regs[x]=rng.randrange(1,20) if j%2 else 0
        spares=[rng.randrange(8) for _ in range(j%13)]
        f=(i,r.CENTER,r.CENTER+r.DEPTH+11+(j%4)*9,regs,spares)
        n,_,_=r.complete(f);ticks+=n;cases+=1
receipt={"states":r.HALT,"frames":cases,"literal_steps":ticks,"sha256":hashlib.sha256((out/(sys.argv[1] if len(sys.argv)>1 else "nf-fused.tm")).read_bytes()).hexdigest()}
print(receipt)
(out/(sys.argv[1]+".frames.json" if len(sys.argv)>1 else "full-frames.json")).write_text(json.dumps(receipt,indent=2)+"\n")



