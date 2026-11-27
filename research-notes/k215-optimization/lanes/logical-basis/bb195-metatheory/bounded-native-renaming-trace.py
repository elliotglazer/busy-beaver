"""Exact six-field fixed-block stack trace for the bounded renaming note.
Small diagnostics only. The transition below determines the arithmetic
one-step relation; this is not a formal bounded-arithmetic proof.
"""
import importlib.util
import json
import hashlib
from datetime import datetime, timezone
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('rename_ref',HERE/'bounded-native-renaming.py')
r=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)

# Config is (stack, return_value, return_degree, error).
# Frame is (original_code, phase, left_result, unused0, left_degree, unused1).
def step(config,x,y):
    frames,ret,degree,error=config
    frames=list(frames)
    if not frames:return config
    n,phase,left,unused0,ldeg,unused1=frames[-1]
    assert unused0==unused1==0
    def fail():return ((),0,0,1)
    if x<1 or y<1 or n<1:return fail()
    if phase==0:
        if n==1:
            frames.pop();return (tuple(frames),1,0,0)
        a,b=r.unpair(n//4);tag=n%4
        if a<1 or b<1:return fail()
        if tag==0:
            frames[-1]=(n,1,0,0,0,0)
            frames.append((a,0,0,0,0,0))
        elif tag==2:
            if b in (x,y):return fail()
            frames[-1]=(n,3,0,0,0,0)
            frames.append((a,0,0,0,0,0))
        else:
            aa=y if a==x else a;bb=y if b==x else b
            ret=4*r.pair(aa,bb)+tag
            degree=2 if x in (a,b) else 0
            frames.pop()
    elif phase==1:
        a,b=r.unpair(n//4)
        assert n%4==0
        frames[-1]=(n,2,ret,0,degree,0)
        frames.append((b,0,0,0,0,0))
    elif phase==2:
        assert n%4==0
        ret=4*r.pair(left,ret);degree=2*max(ldeg,degree)
        frames.pop()
    elif phase==3:
        a,b=r.unpair(n//4)
        assert n%4==2
        ret=4*r.pair(ret,b)+2;degree=2*degree
        frames.pop()
    else:raise AssertionError('invalid phase')
    return (tuple(frames),ret,degree,error)

def execute(c,x,y):
    m=max(2,c,x,y).bit_length()
    configs=[(((c,0,0,0,0,0),),0,0,0)]
    for _ in range(4*m):configs.append(step(configs[-1],x,y))
    assert not configs[-1][0]
    return m,configs

def pack(config,m):
    frames,ret,d,error=config
    assert len(frames)<=m
    w=2*m*m
    fields=[len(frames),ret,d,error]
    fields += [z for frame in frames for z in frame]
    fields += [0]*(6*(m-len(frames)))
    assert len(fields)==4+6*m
    assert all(0<=z<1<<w for z in fields)
    return sum(z<<(j*w) for j,z in enumerate(fields))

def unpack(code,m):
    w=2*m*m;mask=(1<<w)-1
    fields=[(code>>(j*w))&mask for j in range(4+6*m)]
    n,ret,d,error=fields[:4]
    assert n<=m and error<2
    assert all(z==0 for z in fields[4+6*n:])
    frames=tuple(tuple(fields[4+6*i:4+6*i+6]) for i in range(n))
    return frames,ret,d,error

cases=0;packed=0;negative=0;max_bits=0
for f in r.forms:
    c=r.enc(f)
    for y in (1,2,3,5,17):
        m,configs=execute(c,1,y)
        assert configs[-1][1]==r.numeric(c,1,y)
        assert configs[-1][3]==0
        for cfg in configs:
            assert len(cfg[0])<=m
            assert cfg[1].bit_length()<=2*m*m
            assert cfg[2]<=m
        cases+=1
        # Actual big integer trace packing is limited to tiny inputs.
        if m<=8:
            width=32*m**3
            words=[pack(cfg,m) for cfg in configs]
            assert all(z.bit_length()<=width for z in words)
            trace=sum(z<<(j*width) for j,z in enumerate(words))
            assert trace.bit_length()<=256*m**4
            max_bits=max(max_bits,trace.bit_length())
            mask=(1<<width)-1
            for j,cfg in enumerate(configs):
                assert unpack((trace>>(j*width))&mask,m)==cfg
            packed+=1
            corrupted=(configs[-1][0],configs[-1][1]+1,configs[-1][2],0)
            assert step(configs[-2],1,y)!=corrupted
            negative+=1
for f in [('Q',1,('R',1,2)),('Q',3,('R',1,2))]:
    _,configs=execute(r.enc(f),1,3)
    assert configs[-1][3]==1
    negative+=1
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_STACK_TRACE_DIAGNOSTICS_PASS','cases':cases,'tiny_packed_traces':packed,'negative_controls':negative,'max_packed_trace_bits':max_bits,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Executable transition and fixed-width encoding only; not a formal T theorem.'}
(HERE/'bounded-native-renaming-trace-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out))