"""Small append-law and exponent-budget diagnostics; no giant power values."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, random
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('scan',HERE/'bounded-scan-arithmetic.py')
s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)

def main():
    budgets=0
    for m in range(2,501):
        N=65536*m**4;e=12*m*m
        assert 2*m*m<=N and e*(m+1)<=18*m**3<N
        assert 512*m**4<N
        budgets+=1
    rng=random.Random(6341);appends=0;preserved=0;maxbits=0
    for ell in range(9):
        for _ in range(20):
            frames=[]
            for j in range(ell):
                phase=rng.randrange(4)
                frames.append((s.qcode(1,rng.randint(1,4)) if phase==3 else 1,
                               phase,0,0,0,0))
            a,b=rng.randint(1,4),rng.randint(1,4)
            expected=s.build(frames,a,b)
            C,Sfinal,B,P,_,_,_,m=expected;R=B**6
            D=C//B**4;p=1;S=0;row=(0,0,0,0,0,0)
            for i in range(ell):
                assert S<R*p and s.record(S,p,B)==row
                frame=s.record(D,p,B);v=s.qlabel(frame[0]) if frame[1]==3 else None
                _,k,ja,jb,_,_=row
                new=(i+1,k+(frame[1]==3),i+1 if frame[1]==3 and v==a else ja,
                     i+1 if frame[1]==3 and v==b else jb,0,0)
                d=s.packed(new,B);assert d<R
                pnext=R*p;Snext=S+d*pnext
                assert Snext<R*pnext
                for q in s.places(R,p):
                    assert s.record(Snext,q,B)==s.record(S,q,B);preserved+=1
                assert s.record(Snext,pnext,B)==new
                S,p,row=Snext,pnext,new;appends+=1
                maxbits=max(maxbits,S.bit_length())
            assert p==P and S==Sfinal and s.check(*expected)
    out={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_SCAN_EXISTENCE_APPEND_PASS',
         'exponent_budget_checks':budgets,'append_steps':appends,
         'old_records_preserved':preserved,'maximum_scan_bits':maxbits,
         'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'scope':'Finite diagnostics only. Omega1 witnesses are not numerically expanded.'}
    (HERE/'bounded-scan-existence-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(out))
if __name__=='__main__':main()