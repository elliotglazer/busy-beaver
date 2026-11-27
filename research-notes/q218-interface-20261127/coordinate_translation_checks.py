"""Independent tuple semantics and arithmetic path checks for coordinate_translation.py."""
from itertools import product
from math import isqrt
from random import Random
from coordinate_translation import BIND,ENV,F,eq,get,guard,names,nodes,path,translate,update,var


def pair(a,b):
    return (a+b)**2+a+1


def unpair(z):
    if z==0:
        return (0,0)
    s=isqrt(z-1)
    a=z-1-s*s
    return (a,s-a) if a<=s else (0,0)


def val(t,env):
    if t[0]=="v":
        return env[t[1]]
    if t[0]=="p":
        return pair(val(t[1],env),val(t[2],env))
    return unpair(val(t[1],env))[t[0]=="r"]


def encode(values):
    if len(values)==1:
        return values[0]
    mid=len(values)//2
    return pair(encode(values[:mid]),encode(values[mid:]))


def target(f,e,worlds):
    tag=f[0]
    if tag=="f": return False
    if tag in ("e","m"):
        a,b=val(f[1],e),val(f[2],e)
        return a==b if tag=="e" else a<b
    if tag=="i": return not target(f[1],e,worlds) or target(f[2],e,worlds)
    assert tag=="all"
    return all(target(f[2],dict(e)|{f[1]:w},worlds) for w in worlds)


def native(f,env):
    tag=f[0]
    if tag=="f": return False
    if tag in ("eq","rho"):
        a,b=env[f[1]],env[f[2]]
        return a==b if tag=="eq" else a<b
    if tag=="i": return not native(f[1],env) or native(f[2],env)
    assert tag=="all"
    return all(native(f[2],env[:f[1]]+(j,)+env[f[1]+1:]) for j in (0,1))


def path_checks():
    rng=Random(27)
    checks=0
    for n in (1,2,3,5,12,32,73):
        e,v,w=var(2),var(3),var(4)
        for _ in range(30):
            raw=rng.randrange(1<<22)
            z=rng.randrange(1<<15)
            i=rng.randrange(n)
            en={2:raw,3:z}
            changed=val(update(n,i,e,v),en)
            assert nodes(update(n,i,e,v))<=4*((n-1).bit_length()+1)**2
            for j in range(n):
                got=val(get(n,j,w),{4:changed})
                assert got==(z if i==j else val(get(n,j,e),en))
                checks+=1
            assert target(guard(n,i,e,w),en|{4:changed},())
    print(checks,"coordinate read-after-update checks, canonical and malformed raw values")


def semantic_checks():
    rng=Random(149)
    total=0
    for n in (1,2,3):
        d=(n-1).bit_length()
        assignments=list(product((0,1),repeat=n))
        worlds=[encode(v+(0,)*((1<<d)-n)) for v in assignments]
        atoms=[F]+[(tag,i,j) for tag in ("eq","rho") for i in range(n) for j in range(n)]
        bank=list(atoms)
        for _ in range(110):
            if rng.randrange(2):
                f=("all",rng.randrange(n),rng.choice(bank))
            else:
                f=("i",rng.choice(bank),rng.choice(bank))
            if nodes(f)<=80:
                bank.append(f)
        for f in bank:
            for parity in (0,1):
                translated=translate(f,n,var(ENV),parity)
                assert names(translated)<=set((*BIND,ENV))
                for values,w in zip(assignments,worlds):
                    assert target(translated,{ENV:w},worlds)==native(f,values)
                    total+=1
    print(total,"finite native/translated comparisons in two binder parities and three target names")


def guards():
    for bad in ((0,0),(1,-1),(3,3)):
        try:
            path(*bad)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid path accepted")
    try:
        translate(("all",0,("eq",0,0)),1,var(0),0)
    except ValueError:
        pass
    else:
        raise AssertionError("immediate capture accepted")
    # Detect the two ways an incomplete coordinate guard or an incorrect update can break.
    e,w=var(2),var(3)
    one=encode((0,0,1,0))
    two=encode((0,0,0,0))
    assert not target(guard(3,0,e,w),{2:one,3:two},())
    assert target(guard(3,2,e,w),{2:one,3:two},())


if __name__=="__main__":
    path_checks()
    semantic_checks()
    guards()
