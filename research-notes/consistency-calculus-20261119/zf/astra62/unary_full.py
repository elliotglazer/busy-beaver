"""Price MP without a supplied consequent operand. Each call increments D once."""
from pathlib import Path
from collections import Counter,defaultdict
import json,hashlib,sys
root=Path(__file__).resolve().parent;old=root.parent
sys.path.insert(0,'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
import source_language as s
rows=json.loads((old/'zf-source-sites.json').read_text());tree=s.tree(rows)
labels=[q for q in range(210) if q not in (126,178)]
base={(labels[int(q)],int(b)):(int(w),1 if d=='R' else -1,labels[int(t)]) for q,b,w,d,t in (line.split() for line in (old/'baseline/data/zf207.tm').read_text().splitlines())}
entry=74
at={};groups=defaultdict(set);leaves=defaultdict(set)
def visit(n,p,q):
    if s.leaf(n):return
    at[p]=q;groups[n].add(q)
    for b in (0,1):
        if s.leaf(n[b]):
            leaves[n[b],b].add(base[q,b]);continue
        data={-1:1,**{i:int(w) for i,w in enumerate(p+str(b))}};tape=data.copy();z=q;h=len(p)
        for _ in range(100):
            if h==len(p)+1:break
            w,d,z=base[z,tape[h]];tape[h]=w;h+=d
        assert tape==data
        visit(n[b],p+str(b),z)
visit(tree,'',entry)
inc=('CI',4);site='101010100';block=s.subtree(tree,site+'011')
push,copy=block
assert len(s.sites(block))==26
cons=s.subtree(tree,site+'1')
full=next(n for n,qs in groups.items() if 149 in qs)
assert [x[1:] for x in s.sites(full)]==[x[1:] for x in rows[4236:4289]]
def shapes(ls):
 if len(ls)==1:return ls
 return [(a,b) for i in range(1,len(ls)) for a in shapes(ls[:i]) for b in shapes(ls[i:])]
modes={'skip':full, 'before-donor':(inc,full)}
for key,ls in [('pre',[inc,push,copy,cons]),('mid',[push,inc,copy,cons])]:
 for i,t in enumerate(shapes(ls)):modes[key+str(i)]=t
def gen(ident,new,donor,port):
    T=dict(base)
    if port=='nozero':T[114,1]=1,1,99
    elif port=='push-return':T[17,1]=1,1,18
    fresh=210
    def alloc(pair):
        nonlocal fresh
        for q,b in T:
            if b==0 and (T[q,0],T[q,1])==pair:return q
        q=fresh;fresh+=1;T[q,0],T[q,1]=pair
        return q
    def make(n,b):
        if n in groups:return (b,1,min(groups[n]))
        if n==inc:
            if donor is not None:
                return donor if donor[0]==b else (b,1,donor[2])
            return b,1,alloc(((0,1,47),(0,1,46)))
        return b,1,alloc(tuple(make(n[i],i) for i in (0,1)))
    arc=make(new,int(site[-1]))
    for j in reversed(range(len(site))):
        q=at[site[:j]];b=int(site[j])
        if sum(t==q for w,d,t in T.values())==1 or j==0:
            T[q,b]=arc;break
        pair=[T[q,0],T[q,1]];pair[b]=arc;arc=int(site[j-1]),1,alloc(tuple(pair))
    seen=set();todo=[0]
    while todo:
        q=todo.pop()
        if q==209 or q in seen:continue
        seen.add(q);todo.extend(T[q,i][2] for i in (0,1))
    states=sorted(seen);names={q:i for i,q in enumerate(states)};names[209]=len(states)
    lit=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[t]}\n' for (q,b),(w,d,t) in sorted(T.items()) if q in seen)
    newtree=s.replace(tree,site,new)
    if port=='nozero':newtree=s.replace(newtree,'101010111',s.subtree(tree,'1010101111'))
    if port=='push-return':newtree=s.replace(newtree,'101011',s.subtree(tree,'1010101110'))
    nr=s.sites(newtree);cfg=s.graph_intervals(nr);assert cfg==s.graph_arithmetic(nr)[0]
    return states,names,lit,nr
seen=set();out=[]
for port in ('old','nozero','push-return'):
 for ident,new in modes.items():
  for d in [None]+sorted(leaves[inc,0]|leaves[inc,1]):
    states,names,lit,nr=gen(ident,new,d,port)
    h=hashlib.sha256(lit.encode()).hexdigest()
    if h in seen:continue
    seen.add(h);r=dict(port=port,shape=ident,donor=d,states=len(states),table_sha256=h);out.append(r)
    if len(states)>207:continue
    stem='unary-full-'+str(len(out))
    (root/(stem+'.tm')).write_bytes(lit.encode());(root/(stem+'.sites.json')).write_bytes(s.compact(nr))
    rec=dict(states=len(states),sha256=h,source_sha256=hashlib.sha256((root/(stem+'.sites.json')).read_bytes()).hexdigest(),native_to_dense=names,decoder_entry=names[74],source_instructions=len(nr))
    (root/(stem+'-receipt.json')).write_text(json.dumps(rec,indent=2));r['stem']=stem
(root/'unary-full-prices.json').write_text(json.dumps(out,indent=2))
print('min',min(r['states'] for r in out),'total',len(out),Counter(r['states'] for r in out))
print([r for r in out if r['states']<=206][:3])

