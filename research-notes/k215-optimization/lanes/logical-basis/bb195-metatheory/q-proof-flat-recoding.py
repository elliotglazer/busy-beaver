"""Bounded diagnostic for two flat field-stream encodings; no Q logic proof."""
import hashlib, json
from pathlib import Path

CAP = 4096

def gamma(k):
    assert 1 <= k and k.bit_length() <= CAP
    s = bin(k)[2:]
    return '0' * (len(s)-1) + s

def take_gamma(s, i):
    start = i
    while i < len(s) and s[i] == '0':
        i += 1
    if i == len(s): raise ValueError('missing gamma pivot')
    n = i-start+1
    if i+n > len(s): raise ValueError('truncated gamma')
    return int(s[i:i+n], 2), i+n

def encode_gamma(xs):
    assert len(xs) <= CAP and all(0 <= x and (x+1).bit_length() <= CAP for x in xs)
    s = '1' + gamma(len(xs)+1) + ''.join(gamma(x+1) for x in xs)
    if len(s) > CAP: raise ValueError('diagnostic cap')
    return s

def decode_gamma(s):
    if not s or s[0] != '1' or len(s)>CAP or set(s)-{'0','1'}: raise ValueError('header')
    n,i = take_gamma(s,1); n-=1
    if n > len(s): raise ValueError('field count')
    xs=[]
    for _ in range(n):
        x,i=take_gamma(s,i); xs.append(x-1)
    if i != len(s): raise ValueError('trailing bits')
    return xs

def encode_fixed(xs):
    w=max([1]+[(x+1).bit_length() for x in xs])
    s='1'+gamma(len(xs)+1)+gamma(w)+''.join(format(x,f'0{w}b') for x in xs)
    if len(s)>CAP: raise ValueError('diagnostic cap')
    return s

def decode_fixed(s):
    if not s or s[0]!='1' or len(s)>CAP or set(s)-{'0','1'}: raise ValueError('header')
    n,i=take_gamma(s,1); n-=1
    w,i=take_gamma(s,i)
    if n>len(s) or w>len(s) or len(s)-i!=n*w: raise ValueError('length')
    xs=[int(s[i+j*w:i+(j+1)*w],2) for j in range(n)]
    if w != max([1]+[(x+1).bit_length() for x in xs]): raise ValueError('noncanonical width')
    return xs

def main():
    from itertools import product
    cases=[list(xs) for n in range(5) for xs in product(range(5),repeat=n)]
    cases += [[0,2**k-1,2**k,1] for k in range(1,40)]
    maxg=maxf=0
    for xs in cases:
        g=encode_gamma(xs); f=encode_fixed(xs)
        assert decode_gamma(g)==decode_fixed(f)==xs
        assert encode_gamma(decode_fixed(f))==g
        assert encode_fixed(decode_gamma(g))==f
        assert len(f)<=4*(len(g)+2)**2
        assert len(g)<=6*len(f)+4
        maxg=max(maxg,len(g)); maxf=max(maxf,len(f))
    rejected=0
    for dec, good in [(decode_gamma,encode_gamma([0,5,31])),(decode_fixed,encode_fixed([0,5,31]))]:
        for bad in ['', '0'+good[1:],good+'0','1'+'0'*20,good[:-1]]:
            try: dec(bad)
            except ValueError: rejected+=1
            else: raise AssertionError('bad encoding accepted')
    report={'status':'PASS_BOUNDED_DIAGNOSTIC','cases':len(cases),'rejected':rejected,
            'max_gamma_bits':maxg,'max_fixed_bits':maxf,'cap_bits':CAP,
            'q_rule_checker_implemented':False,'kernel_proof':False}
    target=Path(__file__).with_suffix('.json')
    if target.exists(): raise FileExistsError(target)
    target.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print(json.dumps(report))

if __name__=='__main__': main()
