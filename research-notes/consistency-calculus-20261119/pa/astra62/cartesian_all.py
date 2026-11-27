"""Replace least descent by a native universal mode of the cache-generalization opcode."""
from collections import Counter
import hashlib
import json
import random
from cartesian_pa import HERE,e,sp,C,I,J,G,eq,suc,at,lift
from cartesian_iter import basis as iterator_basis
from cartesian_axes import cn,literal
from tagged_cartesian import old_G
from horn_source import layout

def all_(p):return ('all',p,'T')
def basis():
    rows=iterator_basis(True)
    for k in ('d_congruence','d_naturality','descent'):del rows[k]
    p,q,x='a','b','c'
    step=I(p,C(p,J(C('succ','fst'),'snd')))
    rows.update(all_congruence=I(G(p,q),G(all_(p),all_(q))),
                all_naturality=G(C(all_(p),q),all_(C(p,lift(q)))),
                universal_instance=I(all_(p),at(p,x)),
                induction=I(at(p,'F'),I(all_(step),all_(p))))
    return rows

def words(t,cfg):
    side,width,flag,offset=cfg
    if isinstance(t,str):return [t]
    if old_G(t):
        return words(t[1][1],cfg)+words(t[1][2],cfg)+['G']
    l=words(t[1],cfg)
    if t[0]=='all':
        return l+['T','U']
    if t[0]=='It':
        v=l+['inc']*offset
        f=['T']+['inc']*flag
        return (v+f if side=='y' else f+v)+['Aux']
    r=words(t[2],cfg)
    if t[0]=='J':
        return (l+r+['inc']*width if side=='y' else l+['inc']*width+r)+['Aux']
    if t[0]=='C':
        return l+r+['inc','U']
    assert t[0]=='I'
    return l+r+['I']

def prepare(rows,cfg):
    side,width,flag,offset=cfg
    ws={k:words(t,cfg)for k,t in rows.items()}
    mc={'a':e.mac['a'],'b':e.mac['b'],'c':e.mac['c'],'I':e.mac['I'],'U':e.mac['Q'],
        'G':e.mac['E'],'Aux':e.mac['R'],'T':e.mac['Z'],'F':e.mac['F'],'inc':('CI',1)}
    freq=Counter(x for w in ws.values()for x in w if x not in mc)
    nums=[]
    for n in range(1,20):
        for y in range(n+1):
            x=n-y
            tag,inp=(y,x) if side=='y' else (x,y)
            if tag<width and (tag!=flag or inp<offset):nums.append(4*cn(x,y)+1)
    if len(nums)<len(freq):return
    codes=dict(zip(sorted(freq,key=lambda k:(-freq[k],k)),sorted(nums)))
    mc.update({k:literal(n)for k,n in codes.items()})
    return sum(sp.size(mc[x]) for w in ws.values() for x in w),ws,mc,codes

def main():
    rows=basis()
    opts=[]
    for side in ('x','y'):
        for width in (1,2,3,4):
            for flag in range(width):
                for offset in range(5):
                    if flag==0 and offset==0:continue
                    cfg=side,width,flag,offset
                    r=prepare(rows,cfg)
                    if r:opts.append((r[0],cfg))
    best=None
    for _,cfg in sorted(opts)[:16]:
        _,ws,mc,codes=prepare(rows,cfg)
        rng=random.Random(191826)
        for trial in range(8):
            t,order=layout(ws.values(),mc,rng)
            score=(len(sp.nodes(t)),sp.metrics(t)['maximum_depth'])
            if best is None or score<best[0]:best=score,t,order,trial,cfg,codes,ws
    _,emit,order,trial,cfg,codes,ws=best
    tree=sp.apply_closed_splices(e.tree,{(503,2258):emit,(2258,3658):e.mac['Z']})
    raw=e.s.compact(e.s.sites(tree))
    (HERE/'cartesian-all.sites.json').write_bytes(raw)
    out=dict(count=len(rows),schemas=rows,codes=codes,encoding=cfg,variants=len(opts),
             trial=trial,seed=191826,layout_trials=128,emitter=sp.metrics(emit),whole=sp.metrics(tree),
             sha256=hashlib.sha256(raw).hexdigest(),order=[next(k for k,w in ws.items() if w==v) for v in order])
    (HERE/'cartesian-all.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['encoding'],out['codes'],out['emitter'],out['whole'],out['sha256'])
if __name__=='__main__':main()
