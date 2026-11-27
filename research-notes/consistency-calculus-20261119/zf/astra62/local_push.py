"""Price the MP-local common Push under a re-associated compare/return."""
from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'split_price.py')}
exec((root/'split_price.py').read_text(encoding='utf-8-sig').split('def run(protect_fail,keepzero):')[0],ns)
globals().update({k:ns[k] for k in ['base','source','prefix','patch','push','donor','entry','labels','state_at']})
def run(success,ax):
    T=dict(base)
    if ax=='push':patch(T,prefix(4221),(1,1,push))
    def alloc(q0,q1):
        pair=(0,1,q0),(1,1,q1)
        for q,b in list(T):
            if b==0 and (T[q,0],T[q,1])==pair:return q
        q=max(206,max(q for q,b in T))+1
        T[q,0],T[q,1]=pair
        return q
    target='1010111'
    cmp=state_at(target+'0')
    copy=donor if success=='d2h' else state_at(prefix(4321)[:-2])
    assert copy==donor or copy==98
    center=alloc(cmp,copy)
    node=alloc(center,push)
    patch(T,target,(1,1,node))
    states=set();todo=[0]
    while todo:
        q=todo.pop()
        if q in states or q==206:continue
        states.add(q);todo.extend(T[q,b][2] for b in (0,1))
    names={q:i for i,q in enumerate(sorted(states))};names[206]=len(states)
    lit=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[t]}\n' for (q,b),(w,d,t) in sorted(T.items()) if q in states)
    stem='localpush-'+success+'-'+ax
    (root/(stem+'.tm')).write_bytes(lit.encode())
    pieces=[]
    def graft(t,p):
        return [[p+r[len(t):],o,n] for r,o,n in source if r.startswith(t)]
    for i,(p,o,n) in enumerate(source):
        if i==4221 and ax=='push':pieces+=graft(prefix(4302)[:-2],p)
        elif i==4292:
            pieces+=graft(target+'0',target+'00')
            pieces+=graft(prefix(4206)[:-1] if success=='d2h' else prefix(4321)[:-2],target+'01')
            pieces+=graft(prefix(4302)[:-2],target+'1')
        elif not 4292<=i<4328:pieces.append([p,o,n])
    (root/(stem+'.sites.json')).write_text(json.dumps(pieces,separators=(',',':')))
    q=h=0;tape=set()
    for i in range(150001):
        if q==206:break
        w,d,q=T[q,int(h in tape)]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    return dict(stem=stem,states=len(states),sha256=hashlib.sha256(lit.encode()).hexdigest(),decoder_entry=names[entry],halt=i if q==206 else None,bound=150000,source_sha256=hashlib.sha256((root/(stem+'.sites.json')).read_bytes()).hexdigest())
out=[run(c,a) for c in ['d2h','d2t'] for a in ['push','break']]
(root/'localpush-prices.json').write_text(json.dumps(out,indent=2))
print(out)

