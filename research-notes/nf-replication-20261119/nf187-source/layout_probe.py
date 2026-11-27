import fused_source as f
from os.path import commonprefix
segments=[]
ptr=40
for m in [f.macro["read5"]]+sum(f.original,[])+[f.macro["clear4"],f.macro["clear5"]]:
    size=len(f.flatten(m,""))
    segment=f.sites[ptr:ptr+size];p=commonprefix([s[0] for s in segment])
    hit=sum(s[0].startswith(p) for s in f.sites)
    segments.append((m,p,segment,hit==size))
    ptr+=size
print(len(segments),sum(s[-1] for s in segments),[(i,s[1]) for i,s in enumerate(segments) if not s[-1]][:20])
