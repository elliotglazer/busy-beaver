"""Finite checks of a fixed ordinary zipper codec; not a general beta theorem."""
import json, math, random

def pair(a,b): return (a+b)*(a+b+1)//2+b

def unpair(z):
    s=(math.isqrt(8*z+1)-1)//2
    b=z-s*(s+1)//2
    return s-b,b

def enc(q,l,r,Q): return q+Q*pair(l,r)
def dec(v,Q):
    q=v%Q
    l,r=unpair(v//Q)
    return q,l,r

def advance(conf,tab,Q):
    q,l,r=conf
    assert q<Q-1
    write,move,nxt=tab[q,r&1]
    if move==1: return nxt,2*l+write,r//2
    return nxt,l//2,4*(r//2)+2*write+(l&1)

def independent_move(conf,tab,Q):
    q,l,r=conf
    tape={}
    for k in range(l.bit_length()):
        if (l>>k)&1: tape[-1-k]=1
    for k in range(r.bit_length()):
        if (r>>k)&1: tape[k]=1
    w,move,nxt=tab[q,tape.get(0,0)]
    tape[0]=w
    newl=newr=0
    for pos,value in tape.items():
        if not value: continue
        pos-=move
        if pos<0: newl|=1<<(-1-pos)
        else: newr|=1<<pos
    return nxt,newl,newr

def trajectory(tab,Q,cap):
    out=[(0,0,0)]
    while len(out)<=cap and out[-1][0]!=Q-1:
        out.append(advance(out[-1],tab,Q))
    return out

def beta(b,c,i): return b%(1+(i+1)*c)

def beta_accept(b,c,t,tab,Q):
    if dec(beta(b,c,0),Q)!=(0,0,0): return False
    for i in range(t):
        a=dec(beta(b,c,i),Q)
        if a[0]==Q-1: return False
        if advance(a,tab,Q)!=dec(beta(b,c,i+1),Q): return False
    return dec(beta(b,c,t),Q)[0]==Q-1

def crt_trace(values):
    c=math.factorial(len(values))*(max(values)+1)
    x=0; modulus=1
    for i,v in enumerate(values):
        m=1+(i+1)*c
        assert math.gcd(modulus,m)==1
        k=((v-x)*pow(modulus,-1,m))%m
        x+=modulus*k; modulus*=m
    return x,c

def run():
    codec=0
    for q in range(4):
        for l in range(64):
            for r in range(64):
                assert dec(enc(q,l,r,4),4)==(q,l,r)
                codec+=1
    moves=0
    for l in range(32):
        for r in range(32):
            for w in (0,1):
                for move in (-1,1):
                    tab={(0,0):(w,move,1),(0,1):(w,move,1)}
                    conf=(0,l,r)
                    assert advance(conf,tab,3)==independent_move(conf,tab,3)
                    moves+=1
    rng=random.Random(27012026)
    traces=bad=0
    for trial in range(300):
        Q=4
        tab={(q,a):(rng.randrange(2),rng.choice((-1,1)),rng.randrange(Q)) for q in range(Q-1) for a in (0,1)}
        confs=trajectory(tab,Q,32)
        if confs[-1][0]!=Q-1: continue
        values=[enc(*c,Q) for c in confs]
        b,c=crt_trace(values); t=len(values)-1
        assert beta_accept(b,c,t,tab,Q)
        assert b>0 and c>0 and t<=(b-1)//c
        assert len(set(values))==len(values)
        traces+=1
        assert not beta_accept(b+1,c,t,tab,Q)
        bad+=1
    prime_nonexamples=0
    for p in range(5,100):
        if any(p%d==0 for d in range(2,math.isqrt(p)+1)): continue
        seq=[beta(p,1,i) for i in range(p-1)]
        assert seq[0]==seq[-2]==1 and seq[-1]==0
        assert all(x!=0 for x in seq[:-1])
        # Repeated initial configuration before a first halt is impossible
        # for ANY deterministic transition relation, not a counterexample.
        prime_nonexamples+=1
    return {'status':'PASS','codec_roundtrips':codec,'moves_checked_against_sparse_tape':moves,
            'fixed_table_CRT_halting_traces':traces,'corrupt_start_rejections':bad,
            'rejected_prime_sequence_nonexamples':prime_nonexamples,
            'scope':'Finite codec/transition tests only; no polynomial beta-duration bound proved.'}

if __name__=='__main__': print(json.dumps(run(),indent=2))