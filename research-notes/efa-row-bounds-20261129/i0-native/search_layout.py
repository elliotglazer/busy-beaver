"""Screen alternative associativities by literal state count; verify winners with build.py."""
import argparse
from pathlib import Path
path=Path(__file__).with_name('build.py')
ns={'__file__':str(path)}
exec(compile(path.read_text().split('modes=sys.argv')[0],str(path),'exec'),ns)
raw,stock,rows,shape,balanced,graft,tree,audit_words,realization,literal,edges,controls=[ns[x] for x in 'raw stock rows shape balanced graft tree audit_words realization literal edges controls'.split()]
from layout import layout
import heapq
p=argparse.ArgumentParser();p.add_argument('--seeds',type=int,default=200);args=p.parse_args()
best=[];root0=tree((7,1,0));base=ns['donor_parse']();native={t for t,p,e in stock}
for seed in range(args.seeds):
    ns['rows']=rows=list(map(list,raw));ns['newcodes']={};realization.cache_clear()
    ns['erase']=literal((0,0,41),(0,0,41))
    word=layout(seed,base,native,ns['seq'],edges,ns['nop'])
    root=graft(root0,balanced(word,0));height,zeros=audit_words(root)
    if height>94 or zeros>7:continue
    q=realization(root,1,0)
    order=[0];seen={0}
    for a in order:
        for _,_,v in rows[a]:
            if v==7:v=q
            if v>=0 and v not in seen:seen.add(v);order.append(v)
    score=len(order);best.append((score,seed))
print(sorted(best)[:12])

