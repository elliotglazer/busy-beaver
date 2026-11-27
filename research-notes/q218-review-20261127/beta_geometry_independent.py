"""Finite independent checks for the zipper span lemma and counting map."""
import json
from beta_whole_configuration_checks import advance,enc

def span(l,r): return l.bit_length()+max(0,r.bit_length()-1)

def run():
    steps=crossings=0
    Q=7
    for l in range(128):
        for r in range(128):
            old=span(l,r)
            for write in (0,1):
                for move in (-1,1):
                    tab={(0,0):(write,move,1),(0,1):(write,move,1)}
                    q,ll,rr=advance((0,l,r),tab,Q)
                    new=span(ll,rr)
                    assert new<=old+1
                    if new==old+1:
                        assert 2*enc(q,ll,rr,Q)>=Q*4**old
                        crossings+=1
                    steps+=1
    maps=0
    Q=4
    for w in range(8):
        seen={}
        radix=2**(w+1)
        N=Q*(w+1)*radix
        for a in range(w+1):
            vals=[0] if a==0 else range(2**(a-1),2**a)
            for l in vals:
                for r in range(2**(w-a+1)):
                    for q in range(Q):
                        assert span(l,r)<=w and l.bit_length()==a
                        code=(q*(w+1)+a)*radix+l+2**a*r
                        assert 0<=code<N and code not in seen
                        seen[code]=(q,l,r)
                        field,word=divmod(code,radix)
                        qq,aa=divmod(field,w+1)
                        rr,ll=divmod(word,2**aa)
                        assert (qq,ll,rr)==(q,l,r)
                        maps+=1
    thresholds=0
    for h in range(1,65):
        c=2**h-1
        w=h+(h+1).bit_length()+8
        for Q in range(2,9):
            N=Q*(w+1)*2**(w+1)
            assert Q*4**w>2*(1+(2*N+1)*c)
            thresholds+=1
    return {'status':'PASS','span_transition_checks':steps,'first_crossing_checks':crossings,
            'injective_packing_checks':maps,'worst_c_threshold_checks':thresholds,
            'scope':'Finite geometric checks; the unbounded counting step uses the cited PWW theorem.'}

if __name__=='__main__': print(json.dumps(run(),indent=2))