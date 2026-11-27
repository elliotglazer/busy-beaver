"""A closed frozen20 term proposed for binary power; no correctness claim."""
from pathlib import Path
import hashlib,json
from sum_symbolic import System


def build():
    s=System();c,p=s.C,s.P
    one=c(s.S,s.Z);neg=c(s.SUB,p(one,s.I));mul=s.SUM(s.Z,s.R)
    add=lambda a,b:c(s.ADD,p(a,b))
    sub=lambda a,b:c(s.SUB,p(a,b))
    product=lambda a,b:c(mul,p(a,b))
    exp=lambda a:c(s.EXP,a)
    # Division: sum i<x [(i+1)*y <= x], on input (x,y).
    index=s.L;x=c(s.L,s.R);y=c(s.R,s.R)
    summand=c(neg,sub(product(c(s.S,index),y),x))
    division=c(s.SUM(s.Z,summand),p(s.L,s.I))
    remainder=sub(s.L,product(s.R,division))
    a,n=s.L,s.R
    bound=c(s.S,product(c(s.S,a),c(s.S,n)))
    radix=exp(bound)
    numerator=exp(product(bound,c(s.S,n)))
    denominator=sub(radix,a)
    quotient=c(division,p(numerator,denominator))
    power=c(remainder,p(quotient,radix))
    return {'format':'efa-sum-symbolic-term-v1','nodes':s.a.nodes,
        'terms':{'division':division,'remainder':remainder,'binary_power':power},
        'arithmetic_signature':'Z,S,L,R,ADD,SUB,EXP; C,P,SUM',
        'extra_function_symbols':[], 'frozen20_correctness_proved':False,
        'note':'Construction proposal only; defining equations and quotient congruence remain to prove.'}


if __name__=='__main__':
    artifact=build();raw=json.dumps(artifact,separators=(',',':')).encode()+b'\n'
    path=Path(__file__).with_name('binary-power-candidate.json');path.write_bytes(raw)
    print(json.dumps({'nodes':len(artifact['nodes']),'bytes':len(raw),
        'sha256':hashlib.sha256(raw).hexdigest(),'correctness_proved':False}))
