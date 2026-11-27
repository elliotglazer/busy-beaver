"""Finite extensional application algebra with two congruences and a dense G code."""
from collections import Counter
import hashlib
import json
import random
from cartesian_pa import HERE,e,sp,word,schemas
from horn_source import layout

def app(f,x):return ('app',f,x)
def op2(f,x,y):return app(app(f,x),y)
def eq(x,y):return ('G',x,y)
def imp(x,y):return ('I',x,y)
def old_G(t):
    return (not isinstance(t,str) and t[0]=='Aux' and t[2]=='F' and
            not isinstance(t[1],str) and t[1][0]=='J')

def translate(t):
    if isinstance(t,str):return t
    if old_G(t):
        return eq(translate(t[1][1]),translate(t[1][2]))
    a,b=translate(t[1]),translate(t[2])
    if t[0]=='Aux':
        assert b=='T'
        return app('descent_op',a)
    if t[0]=='C':return op2('compose_op',a,b)
    if t[0]=='J':return op2('pair_op',a,b)
    assert t[0]=='I'
    return imp(a,b)

def basis():
    old=schemas()
    for key in ('composition_left','composition_right','pair_left','pair_right','d_congruence'):
        del old[key]
    out={k:translate(t) for k,t in old.items()}
    a,b,c='a','b','c'
    out['app_left']=imp(eq(a,b),eq(app(a,c),app(b,c)))
    out['app_right']=imp(eq(a,b),eq(app(c,a),app(c,b)))
    return out

def codebook(rows):
    mac={'a':e.mac['a'],'b':e.mac['b'],'c':e.mac['c'],
         'I':e.mac['I'],'app':e.mac['Q'],'G':e.mac['E'],'F':e.mac['F']}
    counts=Counter(x for row in rows.values() for x in word(row) if x not in mac)
    codes={name:5+4*i for i,name in enumerate(sorted(counts,key=lambda x:(-counts[x],x)))}
    for name,n in codes.items():
        chunks=[sp.serial([('CI',1)]*min(5,n-i)) for i in range(0,n,5)]
        mac[name]=sp.serial([e.mac['Z']]+chunks)
    return mac,codes

def main():
    rows=basis()
    words={k:word(t) for k,t in rows.items()}
    mac,codes=codebook(rows)
    rng=random.Random(191601)
    best=None
    for i in range(40):
        t,order=layout(words.values(),mac,rng)
        score=(len(sp.nodes(t)),sp.metrics(t)['maximum_depth'])
        if best is None or score<best[0]:best=score,t,order,i
    _,emit,order,i=best
    tree=sp.apply_closed_splices(e.tree,{(503,2258):emit,(2258,3658):e.mac['Z']})
    raw=e.s.compact(e.s.sites(tree))
    (HERE/'tagged-cartesian.sites.json').write_bytes(raw)
    out=dict(rows=len(rows),schemas=rows,codes=codes,emit=sp.metrics(emit),whole=sp.metrics(tree),
             order=[next(k for k,w in words.items() if w==v) for v in order],
             trial=i,trials=40,sha256=hashlib.sha256(raw).hexdigest())
    (HERE/'tagged-cartesian.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['codes'],out['emit'],out['whole'],out['sha256'])

if __name__=='__main__':main()
