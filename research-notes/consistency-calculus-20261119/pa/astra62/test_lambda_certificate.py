from descent_check import check, k, reflexivity
from lambda_certificate import expand, reduce_at, replay

def first(t,p=()):
    if t[0]=='@' and t[1][0]=='l':
        return p
    for index,child in enumerate(t[1:] if t[0] in ('l','@') else ()):
        match=first(child,p+(index,))
        if match is not None:
            return match
    return None

def normal_certificate(t):
    t=expand(t)
    result=[]
    for _ in range(200):
        path=first(t)
        if path is None:
            return result
        result.append(path)
        t=reduce_at(t,path)
    raise ValueError('bounded test exceeded')

if __name__=='__main__':
    u=k.app('K','false')
    v=k.app('S',k.app('K',u),k.app('S','K','K'))
    du,dv=k.app('mu',u),k.app('mu',v)
    proof=reflexivity(du)
    prev=check(proof)
    target=k.eq(dv,dv)
    left,right=normal_certificate(prev),normal_certificate(target)
    assert replay(prev,left)==replay(target,right)
    assert replay(prev,left)!=replay(target,right[:-1])
    assert replay(prev,left)!=replay('false',[])
    print('Joined two SK-normal predicates under d:',len(left),len(right),'beta steps. Both negative controls rejected.')
