"""Small tests of new Cantor/top-frame extraction; no scan replay."""
from pathlib import Path
from datetime import datetime,timezone
from math import isqrt
import hashlib,json,random
HERE=Path(__file__).resolve().parent

def decode_by_max(N):
    s=max(t for t in range(N+1) if t*(t+1)<=2*N)
    b=(2*N-s*(s+1))//2;a=s-b
    assert 0<=a<=N and 0<=b<=N and 2*N==(a+b)*(a+b+1)+2*b
    assert s*(s+1)<=2*N<(s+1)*(s+2)
    return a,b

def reference_decode(N):
    t=(isqrt(8*N+1)-1)//2;b=N-t*(t+1)//2
    return t-b,b

def query_from_number(C,m):
    B=1<<(2*m*m);ell=C%B
    assert ell<=m
    if not ell:return 0,0
    D=C//B**4;t=B**(6*(ell-1));o=(D//t)%B
    return (0,0) if o<=1 else decode_by_max(o//4)

def main():
    decodes=0
    for N in range(1201):
        assert decode_by_max(N)==reference_decode(N);decodes+=1
    rng=random.Random(645);configs=0;maxbits=0
    for m in range(2,9):
        B=1<<(2*m*m)
        for ell in range(m+1):
            for _ in range(15):
                frames=[(rng.randrange(100),rng.randrange(4),0,0,0,0) for _ in range(ell)]
                fields=[ell,rng.randrange(100),0,0]+[v for f in frames for v in f]
                C=sum(v*B**j for j,v in enumerate(fields))
                o=frames[-1][0] if ell else 0
                want=reference_decode(o//4) if o>1 else (0,0)
                assert query_from_number(C,m)==want
                maxbits=max(maxbits,C.bit_length());configs+=1
    result={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_QUERY_EXTRACTION_PASS',
            'cantor_inputs':decodes,'top_frame_configurations':configs,'largest_configuration_bits':maxbits,
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope':'New decoder/extraction diagnostics only; no rerun of completed scans and no kernel claim.'}
    (HERE/'bounded-query-extraction-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result))
if __name__=='__main__':main()