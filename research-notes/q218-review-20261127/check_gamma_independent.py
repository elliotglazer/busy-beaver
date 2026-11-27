"""Independent arithmetic decoder and finite tests; no source-file mutation."""
from pathlib import Path
import hashlib, importlib.util, itertools, json, sys
BASE=Path(__file__).resolve().parent.parent
SRC=BASE/"q218-baseline-20261127"/"ordinary_q_gamma_codec.py"
EXPECTED="8b91cb3fdc267bf2e39c1adf0d36a5cc0fd750c5ee17a52e7823a839857fd738"
assert hashlib.sha256(SRC.read_bytes()).hexdigest()==EXPECTED
spec=importlib.util.spec_from_file_location("gamma_peer",SRC)
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)

def arithmetic_decode(p):
    if type(p) is not int or p<=0: return None
    pos=p.bit_length()-2
    def take(pos):
        zeros=0
        while pos>=0 and not ((p>>pos)&1):
            zeros+=1; pos-=1
        if pos<zeros: raise ValueError
        v=(p>>(pos-zeros))&((1<<(zeros+1))-1)
        return v,pos-zeros-1
    try:
        count,pos=take(pos); count-=1
        if count>pos+1: return None
        fields=[]
        for _ in range(count):
            v,pos=take(pos); fields.append(v-1)
        return tuple(fields) if pos==-1 else None
    except ValueError: return None

counts={"integer_codes":0,"vectors":0,"adversarial":0,"large_label_cases":0}
for p in range(1,1<<17):
    a=arithmetic_decode(p)
    try: b=m.unpack(p)
    except m.BadCode: b=None
    assert a==b,(p,a,b)
    if a is not None: assert m.pack(a)==p
    counts["integer_codes"]+=1
for n in range(5):
    for fs in itertools.product(range(6),repeat=n):
        p=m.pack(fs)
        assert arithmetic_decode(p)==fs
        assert p.bit_length()==2*(n+1).bit_length()+sum(2*(x+1).bit_length()-1 for x in fs)
        assert n<=p.bit_length()
        counts["vectors"]+=1
for raw in (0,-1,True,False,1.0,"3",None):
    try: m.unpack(raw)
    except m.BadCode: pass
    else: raise AssertionError(raw)
    counts["adversarial"]+=1
for bits in (32,256,4096,16384):
    fs=(0,(1<<bits)-1,1<<bits,(1<<bits)+1)
    p=m.pack(fs)
    assert arithmetic_decode(p)==fs
    # Oversized claimed field count with no payload must fail before looping.
    bad=int("1"+m.gamma_positive((1<<bits)+1),2)
    try: m.unpack(bad)
    except m.BadCode: pass
    else: raise AssertionError("count was not bounded")
    counts["large_label_cases"]+=1
print(json.dumps({"status":"PASS","scope":"Independent arithmetic decoder and codec bounds; not a B proof or general calculus translator","counts":counts,"source_sha256":EXPECTED},indent=2))
