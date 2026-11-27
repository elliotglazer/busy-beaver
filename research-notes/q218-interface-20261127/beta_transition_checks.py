"""Finite checks for the fixed-alphabet beta length lemma and bounded CRT transport."""
from math import comb, factorial, gcd, lcm, prod
from itertools import product


def beta(b,c,i):
    return b%(1+(i+1)*c)


def crt_stream(values):
    if not values:
        return 0,1
    c=factorial(len(values))*(1+max(values))
    b,period=0,1
    for i,v in enumerate(values):
        m=1+(i+1)*c
        assert gcd(m,period)==1
        k=((v-b)*pow(period,-1,m))%m
        b+=k*period
        period*=m
    assert all(beta(b,c,j)==v for j,v in enumerate(values))
    return b,c


def ap_checks():
    count=0
    for c in range(1,14):
        for r in range(1,17):
            terms=[1+(r+j)*c for j in range(1,r+1)]
            all_terms=prod(terms)
            value=sum((-1)**j*comb(r-1,j)*(all_terms//x) for j,x in enumerate(terms))
            assert value==c**(r-1)*factorial(r-1)
            common=lcm(*terms)
            assert (common*factorial(r-1))%all_terms==0
            assert common>=2**r
            count+=1
    return count


def stream_checks():
    count=0
    for a in range(1,5):
        final=a
        for n in range(1,7):
            for prefix in product(range(a),repeat=n-1):
                values=prefix+(final,)
                b,c=crt_stream(values)
                bound=max(a+2,2*((a+1)*b.bit_length()+1))
                assert n<=bound
                count+=1
    raw=0
    for a in (1,2,3,4):
        for c in range(7):
            for b in range(400):
                seen=[]
                for j in range(75):
                    v=beta(b,c,j)
                    if v>a: break
                    seen.append(v)
                    if v==a:
                        bound=max(a+2,2*((a+1)*b.bit_length()+1))
                        assert len(seen)<=bound
                        raw+=1
                        break
    return count,raw


if __name__=="__main__":
    print("AP identity/divisibility cases",ap_checks())
    print("CRT streams and raw unique-halt prefixes",stream_checks())
