"""Delete MP field via donor149 and give degenerate AX a consequent-loading branch."""
from pathlib import Path
from collections import Counter
import hashlib,json
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'unary_price.py')};exec((root/'unary_price.py').read_text(encoding='utf-8-sig').split('seen=set();out=[]')[0],ns)
for key in ['s','rows','tree','at','groups','leaves','base']:globals()[key]=ns[key]
D=lambda x:('CD',x)
I=lambda x:('CI',x)
S='101010011111110'; A,B=s.subtree(tree,S); assert len(s.sites(A))==3 and len(s.sites(B))==3
mp='101010100';donor=next(t for t,qs in groups.items() if 149 in qs)
def assemble(T,t,depth,ds,ii):
    def arc(x,b):
        if x in groups:return (b,1,min(groups[x]))
        if x==D(1) or x==I(1):
            choice=ds if x==D(1) else ii
            return choice if choice is not None else (b,1,alloc(((0,1,23 if x==D(1) else 47),(0,1,24))))
        return b,1,alloc(tuple(arc(x[j],j) for j in [0,1]))
    def alloc(pair):
        for q,b in T:
            if b==0 and (T[q,0],T[q,1])==pair:return q
        q=max(209,max(z for z,b in T))+1
        T[q,0],T[q,1]=pair;return q
    return arc(t,depth)
def patch(T,p,action):
    for j in reversed(range(len(p))):
        q=at[p[:j]];b=int(p[j])
        if sum(z==q for w,d,z in T.values())==1 or j==0:
            T[q,b]=action;return
        pair=[T[q,0],T[q,1]];pair[b]=action
        use=next((k for k,t in T if t==0 and (T[k,0],T[k,1])==tuple(pair)),None)
        if use is None:
            use=max(209,max(z for z,b in T))+1;T[use,0],T[use,1]=pair
        action=int(p[j-1]),1,use
def check(t):
    r=s.sites((t,('CH',None)));g=s.graph_intervals(r)
    for T in range(3):
     for D0 in range(5):
      for A0 in range(3):
        v=[0,T,0,0,D0,0,0,A0,0];pc=0
        for step in range(100):
            p,o,k=r[pc];ds=g[pc][1]
            if o=='CH':break
            if o=='CI':v[k]+=1
            elif o=='CD':
                zero=v[k]==0
                if not zero:v[k]-=1
                pc=ds[0 if zero else 1];continue
            pc=ds[0]
        else:return False
        if v!=[0,T,0,0,D0 if not T else 0,D0 if T else 0,A0,0,0]:return False
    return True
def shapes(ls):
    if len(ls)==1:return ls
    return [(a,b) for j in range(1,len(ls)) for a in shapes(ls[:j]) for b in shapes(ls[j:])]
opts=set()
for words in [(A,D(1),I(1),B),(A,D(1),B,I(1)),(D(1),I(1),B,A),(D(1),B,I(1),A)]:
    opts.update(shapes(words))
opts={t for t in opts if check(t)}
def controls(o):
    return [None]+sorted(leaves[o,0])
trial=[];seen=set()
for t in sorted(opts,key=repr):
 for ds in controls(D(1)):
  for ii in controls(I(1)):
    T=dict(base);patch(T,mp,(0,1,149));patch(T,S,assemble(T,t,int(S[-1]),ds,ii))
    seenq=set();todo=[0]
    while todo:
        q=todo.pop()
        if q==209 or q in seenq:continue
        seenq.add(q);todo.extend(T[q,i][2] for i in (0,1))
    names={q:j for j,q in enumerate(sorted(seenq))};names[209]=len(seenq)
    lit=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in seenq)
    digest=hashlib.sha256(lit.encode()).hexdigest()
    if digest in seen:continue
    seen.add(digest);item=dict(states=len(seenq),sha256=digest,guard=s.sites(t),dec=ds,inc=ii);trial.append(item)
    if len(seenq)<=207:
        tag='ax-load-'+str(len(trial));nr=s.sites(s.replace(s.replace(tree,S,t),mp,donor));assert s.graph_intervals(nr)==s.graph_arithmetic(nr)[0]
        (root/(tag+'.tm')).write_bytes(lit.encode());(root/(tag+'.sites.json')).write_bytes(s.compact(nr))
        rec=dict(states=len(seenq),sha256=digest,source_sha256=hashlib.sha256((root/(tag+'.sites.json')).read_bytes()).hexdigest(),native_to_dense=names,source_instructions=len(nr),decoder_entry=names[74])
        (root/(tag+'-receipt.json')).write_text(json.dumps(rec,indent=2));item['stem']=tag
out=dict(valid_shapes=len(opts),tables=len(trial),minimum=min(v['states'] for v in trial),trials=trial)
(root/'ax-load-prices.json').write_text(json.dumps(out,indent=2))
print(out['valid_shapes'],out['tables'],Counter(v['states'] for v in trial))

