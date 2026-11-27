"""Concrete bounded scan formula diagnostics, not a kernel proof.

No sibling imports or generator side effects. Large quantifier ranges in the
literal formula are enumerated by their independently characterized places.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, random

HERE=Path(__file__).resolve().parent

def pow2(n):
    return n>0 and n & (n-1)==0

def pow2_literal(n):
    return n>0 and all(d==1 or d%2==0 or n%d!=0 for d in range(1,n+1))

def place(R,p):
    return pow2(p) and (p-1)%(R-1)==0

def places(R,P):
    p=1
    while p<=P:
        if place(R,p): yield p
        p*=2

def pair(a,b): return (a+b)*(a+b+1)//2+b

def qcode(t,v): return 4*pair(t,v)+2

def qlabel(n):
    # Deliberately bounded search, independent of the production unpair routine.
    for v in range(n+1):
        for t in range(n+1):
            if n==2*(t+v)*(t+v+1)+4*v+2:return v
    return None

def digit(A,p,B): return (A//p)%B

def record(A,p,B): return tuple(digit(A,p*B**j,B) for j in range(6))

def packed(vals,B): return sum(v*B**j for j,v in enumerate(vals))

def build(frames,a,b):
    ell=len(frames);m=max(2,ell)
    B=4
    while B<=max([m,a,b]+[v for f in frames for v in f]):B*=2
    R=B**6;D=sum(packed(f,B)*R**j for j,f in enumerate(frames))
    C=ell+B**4*D
    rows=[(0,0,0,0,0,0)]
    for i,f in enumerate(frames):
        _,k,ja,jb,_,_=rows[-1]
        if f[1]==3:
            v=qlabel(f[0]);assert v is not None
            k+=1
            if v==a:ja=i+1
            if v==b:jb=i+1
        rows.append((i+1,k,ja,jb,0,0))
    P=R**ell;S=sum(packed(row,B)*R**j for j,row in enumerate(rows))
    return C,S,B,P,ell,a,b,m

def check(C,S,B,P,ell,a,b,m):
    if not (m>=2 and ell<=m<B and B>=4 and pow2(B)):return False
    R=B**6
    if not place(R,P) or not S<R*P or digit(C,1,B)!=ell:return False
    D=C//B**4
    for p in places(R,P):
        i,k,ja,jb,e,f=record(S,p,B)
        if not (0<=k<=i<=ell and 0<=ja<=i and 0<=jb<=i and e==f==0):return False
        if p==1 and (i,k,ja,jb)!=(0,0,0,0):return False
        if p==P:
            if i!=ell:return False
            continue
        o,phase,_,_,_,_=record(D,p,B)
        if phase>3:return False
        label=qlabel(o) if phase==3 else None
        if phase==3 and label is None:return False
        expected=(i+1,k+(phase==3),i+1 if phase==3 and label==a else ja,
                  i+1 if phase==3 and label==b else jb,0,0)
        if record(S,R*p,B)!=expected:return False
    return True

def invariant(args):
    C,S,B,P,ell,a,b,m=args;R=B**6;D=C//B**4
    previous=[]
    for p in places(R,P):
        i,k,ja,jb,_,_=record(S,p,B)
        assert i==len(previous)
        active=[q for q in previous if record(D,q,B)[1]==3]
        assert k==len(active)
        assert sorted(record(S,q,B)[1] for q in active)==list(range(k))
        for v,j in ((a,ja),(b,jb)):
            matches=[q for q in active if qlabel(record(D,q,B)[0])==v]
            if not matches:assert j==0
            else:
                q=max(matches)
                assert j==record(S,q,B)[0]+1
                assert all(qlabel(record(D,t,B)[0])!=v for t in active if t>q)
        previous.append(p)

def set_scan_field(args,pos,field,value):
    vals=list(args);B=vals[2];R=B**6;p=R**pos*B**field
    vals[1]+=(value-digit(vals[1],p,B))*p
    return tuple(vals)

def main():
    arithmetic=0
    for n in range(1,2049):
        assert pow2(n)==pow2_literal(n);arithmetic+=1
    for R in (4,8,16,32,64):
        for p in range(1,8193):
            if place(R,p):
                assert p==1 or (p%R==0 and place(R,p//R))
                assert place(R,R*p)
                assert not any(place(R,q) for q in range(p+1,min(R*p,8193)))
                arithmetic+=1
    rng=random.Random(631)
    cases=0;rows=0;maxbits=0
    for ell in range(8):
        for _ in range(25):
            frames=[];depth=0
            for i in range(ell):
                phase=rng.randrange(4)
                if phase==3:
                    o=qcode(1,rng.randint(1,4));fresh=20+depth;depth+=1
                else:o=rng.randint(1,9);fresh=0
                frames.append((o,phase,0,0,fresh,0))
            args=build(frames,rng.randint(1,4),rng.randint(1,4))
            assert check(*args);invariant(args)
            cases+=1;rows+=ell+1;maxbits=max(maxbits,args[1].bit_length())
    f=[(qcode(1,1),3,0,0,20,0),(qcode(1,2),3,0,0,21,0),(qcode(1,1),3,0,0,22,0)]
    base=build(f,1,2);bad=[]
    bad.append(set_scan_field(base,3,2,1)) # nearest-match corruption
    bad.append(set_scan_field(base,2,1,1)) # count corruption
    bad.append(set_scan_field(base,1,0,0)) # index corruption
    bad.append(set_scan_field(base,2,4,1)) # reserved field corruption
    for field,value in ((3,base[3]*2),(4,2),(1,base[1]+base[2]**6*base[3])):
        vals=list(base);vals[field]=value;bad.append(tuple(vals))
    vals=list(base);B=base[2];D=base[0]//B**4;old=digit(D,1,B)
    vals[0]+=(1-old)*B**4;bad.append(tuple(vals)) # phase3 not Q
    assert all(not check(*x) for x in bad)
    out={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_ARITHMETIC_SCAN_PASS',
         'arithmetic_checks':arithmetic,'scan_cases':cases,'scan_rows':rows,
         'negative_controls':len(bad),'maximum_scan_bits':maxbits,
         'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'scope':'Finite diagnostics of the displayed bounded formula and invariant, not a kernel theorem.'}
    (HERE/'bounded-scan-arithmetic-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(out))
if __name__=='__main__':main()