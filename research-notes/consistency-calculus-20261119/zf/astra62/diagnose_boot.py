import json
from pathlib import Path
root=Path(__file__).resolve().parent
for stem in ('cold-selector206','ax-implicit-mp','implicit-swap'):
    rows=json.loads((root/(stem+'.sites.json')).read_text()); ps={p:i for i,(p,*_) in enumerate(rows)}
    tab={(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t)) for q,b,w,d,t in (l.split() for l in (root/(stem+'.tm')).read_text().splitlines())}
    meta=json.loads((root/(stem+'-receipt.json')).read_text());entry=meta['decoder_entry']
    q=h=0;tape=set();summary=[];entries=0;last=[]
    for n in range(1000001):
        if q==entry:
            p=''
            for j in range(41):
                p+=str(int(h+j in tape))
                if p in ps:break
            entries+=1;last=(last+[[n,ps.get(p),h,len(tape)]])[-4:]
        if n in (100,1000,10000,100000,1000000) or (q,0) not in tab:
            summary.append([n,q,h,len(tape),entries,last])
        if (q,0) not in tab:break
        b=int(h in tape);w,d,q=tab[q,b]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    print(stem,summary[-1])
    (root/(stem+'-boot-diagnostic.json')).write_text(json.dumps(summary))

