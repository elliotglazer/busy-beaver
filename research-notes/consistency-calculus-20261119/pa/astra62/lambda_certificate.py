"""Check explicit beta-reduction paths to a shared erased lambda term."""

def var(n):
    return ('v',n)

def lam(t):
    return ('l',t)

def app(a,b):
    return ('@',a,b)

def expand(t):
    if t == 'K':
        return lam(lam(var(1)))
    if t == 'S':
        return lam(lam(lam(app(app(var(2),var(0)),app(var(1),var(0))))))
    if isinstance(t,str):
        return ('c',t)
    return app(expand(t[1]),expand(t[2]))

def shift(t,amount,depth=0):
    if t[0]=='v':
        return var(t[1]+amount) if t[1]>=depth else t
    if t[0]=='c':
        return t
    if t[0]=='l':
        return lam(shift(t[1],amount,depth+1))
    return app(shift(t[1],amount,depth),shift(t[2],amount,depth))

def instantiate(body,argument,depth=0):
    if body[0]=='v':
        idx=body[1]
        if idx==depth:
            return shift(argument,depth)
        return var(idx-1) if idx>depth else body
    if body[0]=='c':
        return body
    if body[0]=='l':
        return lam(instantiate(body[1],argument,depth+1))
    return app(instantiate(body[1],argument,depth),instantiate(body[2],argument,depth))

def reduce_at(t,path):
    if not path:
        if t[0]!='@' or t[1][0]!='l':
            raise ValueError('expected lambda redex')
        return instantiate(t[1][1],t[2])
    first,*rest=path
    if first==0 and t[0]=='l':
        return lam(reduce_at(t[1],rest))
    if first==0 and t[0]=='@':
        return app(reduce_at(t[1],rest),t[2])
    if first==1 and t[0]=='@':
        return app(t[1],reduce_at(t[2],rest))
    raise ValueError('invalid lambda address')

def replay(term,paths):
    result=expand(term)
    for path in paths:
        result=reduce_at(result,path)
    return result
