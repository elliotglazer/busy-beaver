from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'retime.py')};exec((root/'retime.py').read_text(encoding='utf-8-sig').split('facts=[]')[0],ns)
globals().update({k:v for k,v in ns.items() if not k.startswith('__')})
def serial(a,b):
    return (a,b)
r6=ops[29:50];r2=ops[119:138]
assert r2[:7]==r6[:7] and r2[7]=='incT' and r2[8:]==r6[7:-3] and r6[-3:]==['push','copyH','cons']
# The physical A register is the source of copyA.
assert any(tuple(a[1:])==('CD',7) for a in s.sites(tree)[bind[24][0]:bind[24][1]]) or any(tuple(a[1:])==('CD',7) for i,o in enumerate(ops) if o=='copyA' for a in s.sites(tree)[slice(*bind[i])])
def blk(i,j,mode):
    ls=sp.closed_forest(tree,bind[i][0],bind[j-1][1])
    return (sp.serial if mode==0 else balanced)(ls)
inc=('CI',1);ca=('CD',7);ia=('CI',7);skip=('CB',1)
def pos(P):return ca,(ia,P)
def neg(P):return (ca,(ia,skip)),P
facts=[];best=1000
for mode in (0,1):
 for flip in (0,1):
  for preCount in (1,2,3,4,5,6,7):
   for postCount in (0,1,2,3):
    try:
        begin=36-preCount;end=47-postCount
        first=(blk(begin,36,mode),(neg if flip else pos)(inc))
        last=(pos if flip else neg)(blk(47,50,mode))
        if postCount:last=(blk(end,47,mode),last)
        edits={(bind[begin][0],bind[35][1]):first,(bind[end][0],bind[49][1]):last,(bind[119][0],bind[137][1]):blk(119,120,mode)}
        nt=sp.apply_closed_splices(tree,edits);n,T,live=price(nt)
    except (AssertionError,KeyError,ValueError):continue
    facts.append([mode,flip,preCount,postCount,n]);best=min(n,best)
    if n<=206:
        ids={q:i for i,q in enumerate(sorted(live))};ids[209]=n;stem=f'fused26-{mode}-{flip}-{preCount}-{postCount}'
        (root/(stem+'.tm')).write_bytes(''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in live).encode())
        (root/(stem+'.sites.json')).write_bytes(s.compact(s.sites(nt)))
(root/'fused26-prices.json').write_text(json.dumps(facts));print(len(facts),best)
