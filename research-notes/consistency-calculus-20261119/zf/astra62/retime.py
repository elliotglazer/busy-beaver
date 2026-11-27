"""Retiming AX input reads while preserving the entire symbolic Store output."""
from pathlib import Path
from functools import cache
import re,itertools,json,sys,random
root=Path(__file__).resolve().parent
old=root.parent;ref=old.parent/'review/zf-emitter-reference'
ns={'__file__':str(root/'unary_price.py')}
exec((root/'unary_price.py').read_text(encoding='utf-8-sig').split('inc=(\'CI\',4)')[0],ns)
s,tree,base,at,groups,leaves=[ns[k] for k in ('s','tree','base','at','groups','leaves')]
import source_splice as sp
ops=re.findall(r'\.(\w+)',re.search(r'def program : List Op := \[(.*?)\]',(ref/'AXArithmetic.lean').read_text(),re.S)[1])
bind={}
for p in ref.glob('ModelNativeAXBindings*.lean'):
    for i,op,a,b in re.findall(r'theorem op_(\d+) : Realizes \(M:=M\) \.(\w+) (\d+) (\d+)',p.read_text(encoding='utf8')):bind[int(i)]=(int(a),int(b))
code=(old/'permute_emitter.py').read_text();sym={};exec(code[code.index("Z=('zero',)"):code.index('result,trace=')],sym)
expected=sym['run'](ops)[0]
def price(new):
    T=dict(base);rev={(T[q,0],T[q,1]):q for q,b in T if b==0};nid=210
    def allocate(edges):
        nonlocal nid
        if edges in rev:return rev[edges]
        q=nid;nid+=1;rev[edges]=q;T[q,0],T[q,1]=edges;return q
    @cache
    def emit(n):
        if n in groups:return min(groups[n])
        return allocate(tuple(edge(c,b) for b,c in enumerate(n)))
    def edge(n,b):
        if not s.leaf(n):return (b,1,emit(n))
        return min(leaves[n,b])
    def align(t,u,p):
        if t==u:return at[p]
        edges=[]
        for b in (0,1):
            z=base[at[p],b]
            if t[b]==u[b]:edges.append(z)
            elif not s.leaf(t[b]) and not s.leaf(u[b]):edges.append((b,1,align(t[b],u[b],p+str(b))))
            else:edges.append(edge(t[b],b))
        return allocate(tuple(edges))
    q=align(new,tree,'');T[74,0],T[74,1]=T[q,0],T[q,1]
    live=set();ls=[0]
    while ls:
        q=ls.pop()
        if q==209 or q in live:continue
        live.add(q);ls.extend(T[q,b][2] for b in (0,1))
    return len(live),T,live
def balanced(ls):
    if len(ls)==1:return ls[0]
    m=len(ls)//2;return balanced(ls[:m]),balanced(ls[m:])
facts=[];best=999
perm0=list(range(len(ops)))
for a in (7,13):
    for dest in range(max(0,a-8),min(29,a+9)):
        if a==dest:continue
        perm=perm0.copy();perm.insert(dest,perm.pop(a));lo,hi=min(a,dest),max(a,dest)+1
        if sym['run']([ops[x] for x in perm])[0]!=expected:continue
        try:
            blocks=[sp.closed_forest(tree,*bind[i]) for i in perm[lo:hi]]
        except AssertionError:continue
        for mode in range(8):
            chunks=[sp.serial(k) for k in blocks] if mode&1 else sum(blocks,[])
            newtree=sp.apply_closed_splices(tree,{(bind[lo][0],bind[hi-1][1]):(balanced if mode&2 else sp.serial)(chunks)})
            if mode>=4:
                changes={bind[j]:(balanced if mode&1 else sp.serial)(blocks[j-lo]) for j in range(lo,hi) if ops[perm[j]]!=ops[j]}
                newtree=sp.apply_closed_splices(tree,changes)
            try:n,T,live=price(newtree)
            except (KeyError,ValueError):continue
            facts.append([a,dest,mode,n]);best=min(best,n)
            if n<=206:
                ids={q:i for i,q in enumerate(sorted(live))};ids[209]=n
                stem=f'retimed-{a}-{dest}-{mode}'
                (root/(stem+'.tm')).write_bytes(''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in live).encode())
                (root/(stem+'.sites.json')).write_bytes(s.compact(s.sites(newtree)))
(root/'retimed-prices.json').write_text(json.dumps(facts));print(len(facts),best)

