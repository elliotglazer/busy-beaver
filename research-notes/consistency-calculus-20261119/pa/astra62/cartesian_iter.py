"""Replace four arithmetic recursion schemas by two parameterized iteration schemas."""
from collections import Counter
import hashlib
import json
import random
import argparse
from cartesian_pa import HERE,e,sp,schemas,C,J,eq,suc,G,I,lift,d
from tagged_cartesian import old_G
from cartesian_axes import cn,literal
from horn_source import layout

def basis(derive_peano=False):
    b=schemas()
    for key in ('add_zero','add_succ','mul_zero','mul_succ'):
        del b[key]
    if derive_peano:
        del b['succ_nonzero'],b['succ_injective']
    f,n,s='a','b','c'
    it=('It',f,'T')
    at_n=C(it,J(n,s))
    b['iteration_zero']=eq(C(it,J('F',s)),C('snd',s))
    b['iteration_succ']=eq(C(it,J(suc(n),s)),C(f,J(at_n,C('fst',s))))
    return b

def reduced(rows,mode):
    rows=dict(rows)
    for k in ('pair_left','pair_right','paired_composition','d_congruence','d_naturality'):
        del rows[k]
    a,b,c='a','b','c'
    rows['pair_extensionality']=I(G(C('fst',a),C('fst',b)),
                                I(G(C('snd',a),C('snd',b)),G(a,b)))
    rows['d_joint']=I(G(C(a,lift(c)),b),G(C(d(a),c),d(b)))
    if mode in (16,17):
        del rows['id_left']
        if mode==16:
            del rows['id_right']
        def replace_id(t):
            if isinstance(t,str):
                return J('fst','snd') if t=='id' else t
            return (t[0],replace_id(t[1]),replace_id(t[2]))
        rows={k:replace_id(t) for k,t in rows.items()}
    assert len(rows)==mode
    return rows

def make_words(t,config):
    side,width,dy,do,iy,io=config
    if isinstance(t,str):return [t]
    if old_G(t):
        return make_words(t[1][1],config)+make_words(t[1][2],config)+['G']
    l=make_words(t[1],config)
    if t[0] in ('Aux','It'):
        assert t[2]=='T'
        fixed,off=(dy,do) if t[0]=='Aux' else (iy,io)
        val=l+['inc']*off
        tag=['T']+['inc']*fixed
        return (val+tag if side=='y' else tag+val)+['Aux']
    r=make_words(t[2],config)
    if t[0]=='J':
        return (l+r+['inc']*width if side=='y' else l+['inc']*width+r)+['Aux']
    return l+r+[t[0]]

def prepare(rows,cfg):
    side,width,dy,do,iy,io=cfg
    if iy==0 and io==0:return
    words={k:make_words(t,cfg) for k,t in rows.items()}
    mc={'a':e.mac['a'],'b':e.mac['b'],'c':e.mac['c'],'I':e.mac['I'],'C':e.mac['Q'],
        'G':e.mac['E'],'Aux':e.mac['R'],'T':e.mac['Z'],'F':e.mac['F'],'inc':('CI',1)}
    freq=Counter(y for w in words.values() for y in w if y not in mc)
    nums=[]
    for s in range(1,25):
        for y in range(s+1):
            x=s-y
            tag,n=(y,x) if side=='y' else (x,y)
            if tag>=width or (tag==dy and n>=do) or (tag==iy and n>=io):continue
            nums.append(4*cn(x,y)+1)
    if len(nums)<len(freq):return
    codes=dict(zip(sorted(freq,key=lambda k:(-freq[k],k)),sorted(nums)))
    mc.update({k:literal(n) for k,n in codes.items()})
    cost=sum(sp.size(mc[y]) for w in words.values() for y in w)
    return cost,words,mc,codes

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--derive-peano',action='store_true')
    parser.add_argument('--rows',type=int,choices=(16,17,18))
    args=parser.parse_args()
    derive_peano=args.derive_peano or args.rows is not None
    rows=basis(derive_peano)
    stem='cartesian-iterator21' if derive_peano else 'cartesian-iterator'
    if args.rows:
        rows=reduced(rows,args.rows)
        stem='cartesian-iterator'+str(args.rows)
    opts=[]
    for side in ('x','y'):
        for width in (2,3,4):
            for dy in range(width):
                for iy in range(width):
                    if iy==dy:continue
                    for do in range(4):
                        for io in range(4):
                            cfg=(side,width,dy,do,iy,io)
                            p=prepare(rows,cfg)
                            if p:opts.append((p[0],cfg))
    best=None
    for _,cfg in sorted(opts)[:16]:
        _,words,mc,codes=prepare(rows,cfg)
        rng=random.Random(191825)
        for trial in range(8):
            t,order=layout(words.values(),mc,rng)
            score=(len(sp.nodes(t)),sp.metrics(t)['maximum_depth'])
            if best is None or score<best[0]:
                best=score,t,order,trial,cfg,codes,words
    _,emit,order,trial,cfg,codes,words=best
    tree=sp.apply_closed_splices(e.tree,{(503,2258):emit,(2258,3658):e.mac['Z']})
    raw=e.s.compact(e.s.sites(tree))
    (HERE/(stem+'.sites.json')).write_bytes(raw)
    out=dict(count=len(rows),schemas=rows,codes=codes,encoding=cfg,variants=len(opts),
             trial=trial,seed=191825,layout_trials=128,emitter=sp.metrics(emit),whole=sp.metrics(tree),
             sha256=hashlib.sha256(raw).hexdigest(),order=[next(k for k,w in words.items() if w==v) for v in order])
    (HERE/(stem+'.json')).write_text(json.dumps(out,indent=2)+'\n')
    print(out['encoding'],out['codes'],out['emitter'],out['whole'],out['sha256'])
if __name__=='__main__':main()
