"""Check the exact finite numerical graphs used in the iterator reduction."""
from math import isqrt

def pair(x,y):return (x+y)*(x+y+1)//2+y
def inverse(v):
    s=(isqrt(8*v+1)-1)//2
    y=v-s*(s+1)//2
    return s-y,y

def iterator(f,u):
    n,s=inverse(u)
    param,value=inverse(s)
    for _ in range(n):
        value=f(pair(value,param))
    return value

def add(u):
    x,y=inverse(u)
    return iterator(lambda env:inverse(env)[0]+1,pair(y,pair(0,x)))

def mul(u):
    x,y=inverse(u)
    return iterator(add,pair(y,pair(x,0)))

def predstep(env):
    state,_=inverse(env)
    _,cur=inverse(state)
    return pair(cur,cur+1)

if __name__=='__main__':
    for x in range(17):
        for y in range(17):
            assert add(pair(x,y))==x+y
            assert mul(pair(x,y))==x*y
    for x in range(30):
        state=iterator(predstep,pair(x,pair(0,pair(0,0))))
        assert inverse(state)==(max(0,x-1),x)
        assert iterator(lambda env:0,pair(x,pair(0,1)))==int(x==0)
    print('289 arithmetic input pairs and 30 predecessor/zero-test inputs passed')
