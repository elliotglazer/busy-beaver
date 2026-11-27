from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'retime.py')};exec((root/'retime.py').read_text(encoding='utf-8-sig').split('facts=[]')[0],ns)
globals().update({k:v for k,v in ns.items() if not k.startswith('__')})
print([(i,ops[i],bind[i]) for i in range(119,124)])
p=120
assert ops[p-1:p+2]==['push','copyH','push']
facts=[]
for L in range(119,p+1):
 for H in range(p+2,139):
  for m in (0,1,2,3):
    try:
        groups0=[sp.closed_forest(tree,*bind[i]) for i in range(L,H) if i!=p]
        chunks=[sp.serial(f) for f in groups0] if m&1 else sum(groups0,[])
        nt=sp.apply_closed_splices(tree,{(bind[L][0],bind[H-1][1]):(balanced if m&2 else sp.serial)(chunks)})
        n,T,live=price(nt)
    except (AssertionError,KeyError,ValueError):continue
    facts.append([n,L,H,m])
    if n==min(k[0] for k in facts):
        ids={q:i for i,q in enumerate(sorted(live))};ids[209]=n
        stem='outstar-best';lit=''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in live).encode()
        (root/(stem+'.tm')).write_bytes(lit);(root/(stem+'.sites.json')).write_bytes(s.compact(s.sites(nt)))
(root/'outstar-prices.json').write_text(json.dumps(facts));print(len(facts),min(facts))
def keep(nt,tag):
    n,T,live=price(nt); print(tag,n)
    if n<=219:
        ids={q:i for i,q in enumerate(sorted(live))};ids[209]=n;stem=f'outstar-{tag}'
        lit=''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in live).encode()
        (root/(stem+'.tm')).write_bytes(lit);(root/(stem+'.sites.json')).write_bytes(s.compact(s.sites(nt)))
for code in [('CD',6),('CB',1),('CD',1)]:
    # R1=0 from the immediately preceding push, R6=0 by macro boundary.
    nt=s.replace(tree,s.sites(tree)[1696][0],code)
    try:keep(nt,code[0]+str(code[1]))
    except (ValueError,KeyError) as ex:print(ex)
try:keep(sp.apply_closed_splices(tree,{bind[p]:None}),'erase7')
except AssertionError as ex:print(ex)

