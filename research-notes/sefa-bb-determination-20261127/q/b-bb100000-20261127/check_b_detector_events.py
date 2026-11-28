"""Finite controls for explicit event witnesses, deterministic table recovery and CRT."""
from itertools import product
from math import factorial
import json

def trace(tab,stop):
    N=len(tab)//2; h=stop; tape={};q=0;out=[]
    for _ in range(stop):
        r=tape.get(h,0); a=tab[2*q+r];w=a%2;d=(a//2)%2
        out.append((q,h,r,w,d));tape[h]=w;h+=2*d-1;q=a//4
        if q==N:
            # Normalize initial offset to t, exactly as in the mathematical predicate.
            t=len(out);delta=t-stop
            return [(q,x+delta,r,w,d)for q,x,r,w,d in out]+[(q,h+delta,0,0,0)]
    return None

def event_model(rows,N,u):
    t=len(rows)-1
    if not 0<t<=u.bit_length() or rows[0][:2]!=(0,t) or rows[-1][0]!=N:return None
    table={}
    for i,(q,h,r,w,d) in enumerate(rows[:-1]):
        if not 0<=q<N or r not in(0,1) or w not in(0,1) or d not in (0,1):return None
        q1,h1,*_=rows[i+1]
        if h1!=h+2*d-1:return None
        earlier=[(j,row[3])for j,row in enumerate(rows[:i])if row[1]==h]
        if r!=(earlier[-1][1] if earlier else 0):return None
        action=(w,d,q1);key=(q,r)
        if table.setdefault(key,action)!=action:return None
    return [4*a[2]+2*a[1]+a[0]for q in range(N)for r in (0,1)for a in [table.get((q,r),(0,0,0))]]

def crt(rows):
    vals=[v for row in rows for v in row]
    c=(1+max(vals))*factorial(len(vals)+1); b=0;M=1
    for i,v in enumerate(vals,1):
        m=1+i*c;b+=M*((v-b)*pow(M,-1,m)%m);M*=m
    assert [b%(1+i*c)for i in range(1,len(vals)+1)]==vals
    return b,c

def main():
    checked=0;halting=0;distinct=set();longest=0
    for N in (1,2):
        for tab in product(range(4*(N+1)),repeat=2*N):
            checked+=1;rows=trace(tab,9)
            if rows is None:continue
            halting+=1;t=len(rows)-1;model=event_model(rows,N,1<<(t-1))
            assert model is not None and trace(model,9)==rows
            assert event_model(rows,N,(1<<(t-1))-1) is None
            tup=tuple(rows)
            if tup not in distinct:
                crt(rows);distinct.add(tup)
            longest=max(longest,t)
    # Same (q,read) given two different directions/next controls on a legal tape trajectory.
    fake=[(0,2,0,0,1),(0,3,0,0,0),(2,2,0,0,0)]
    assert event_model(fake,2,2) is None
    assert event_model([(0,1,1,0,1),(1,2,0,0,0)],1,1) is None
    assert event_model([(0,1,0,1,0),(1,2,0,0,0)],1,1) is None
    assert event_model([(0,1,0,1,1),(0,2,0,0,0)],1,1) is None
    print(json.dumps(dict(status='PASS',all_one_and_two_state_tables=checked,
       actual_halts_within_nine=halting,distinct_explicit_event_histories_and_CRT_codes=len(distinct),
       longest_first_halt=longest,invalid_directed_read_move_terminal_fixtures=4)))
if __name__=='__main__':main()
