from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
OLD=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\formula-encoding\pa196-backend')
def read(p):
    out={}
    for line in p.read_text().splitlines():
        if line.startswith('#'): continue
        q,b,w,d,t=line.split();out[int(q),int(b)]=(int(w),1 if d=='R' else -1,int(t))
    return out
pa=read(OLD/'native196.tm')
zf=read(ROOT/'zf209.tm'); nn=read(ROOT/'zf207.tm')
labels=[q for q in range(210) if q not in (126,178)]
new={(labels[q],b):(w,d,labels[t]) for (q,b),(w,d,t) in nn.items()}
graphs={'pa':(pa,254),'zf':(zf,209)}
nodes=[(g,q) for g,(T,h) in graphs.items() for q in sorted({q for q,b in T}|{h})]
part={k:int(k[1]==graphs[k[0]][1]) for k in nodes}
for _ in range(1000):
    sigs={}; nxt={}
    for g,q in nodes:
        T,h=graphs[g]
        sig=None if q==h else tuple((w,d,part[g,t]) for w,d,t in (T[q,0],T[q,1]))
        nxt[g,q]=sigs.setdefault(sig,len(sigs))
    if all((part[a]==part[b])==(nxt[a]==nxt[b]) for a in nodes for b in nodes):break
    part=nxt
mapping={q:[p for g,p in nodes if g=='pa' and part[g,p]==part['zf',q]] for q in range(210)}
changes=[{'old_key':k,'old':zf[k],'new':v,'pa_equiv':mapping[k[0]],'new_target_pa_equiv':mapping[v[2]]} for k,v in new.items() if zf[k]!=v]
print(json.dumps({'mapped_count':sum(bool(x) for x in mapping.values()),'changes':changes,'omitted':[{'q':q,'pa':mapping[q],'rows':[zf[q,b] for b in (0,1)]} for q in (126,178)]},indent=2))
(ROOT/'decoder-comparison.json').write_text(json.dumps({'mapping':mapping,'changes':changes},indent=2)+'\n')
