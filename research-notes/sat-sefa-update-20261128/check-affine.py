"""Repeat the two independent one-step dispatch simulations on all SEFA360 sites."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
lanes = Path(sys.argv[1]).resolve()
here = Path(__file__).resolve().parent
sys.path.insert(0,str(lanes / 'formula-encoding/pa196-backend'))
import runtime_footprint as rt

path = lanes / 'k214-lean/Runtime/check_runtime_contracts.py'
assert hashlib.sha256(path.read_bytes()).hexdigest() == '1fd0ba55dd72f8ceb6d097a76beecf5b0cfc1d150cfeb0dd9aa033622b1c22ba'
spec = importlib.util.spec_from_file_location('duration_port',path)
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
src = (here/'sefa21.sites.json').read_bytes()
data = (here/'allocation/candidate.native.tm').read_bytes()
assert hashlib.sha256(src).hexdigest() == 'de132fb7e1f8fcd634bac0116a9a60694757992172f9f39fa07bb53156986a10'
assert hashlib.sha256(data).hexdigest() == '3da64639f43e780d48047e3f37b79ffce39bb45cf1ad2df2af4356642dfa41cc'
rows = json.loads(src)
T = {}
for line in data.decode().splitlines():
    if line.startswith('#!'):
        continue
    q,b,w,d,t = line.split()
    key = int(q), int(b)
    assert key not in T
    T[key] = int(w),d=='R',int(t)
assert len(T)==696
rt.b.T = {k:(w,1 if right else -1,t) for k,(w,right,t) in T.items()}
edges = rt.b.s.graph_intervals(rows)
assert edges == rt.b.s.graph_arithmetic(rows)[0]

def frame(i,extra=0,effect=('none',)):
    bits=rows[i][0]
    assert len(bits)<=64
    right=tuple(g.B(b) for b in bits)+(g.R(0,1,64+extra-len(bits)),g.B(1),g.X(('plain',effect)))
    return 84,False,(g.B(1),),right

records=[]
maxima=[0]*13
for i,(_,op,a) in enumerate(rows):
    for zero in ([True,False] if op=='CD' else [None]):
        branch=None if zero is None else (g.PHYS[a],zero)
        effect=(('inc',g.PHYS[a]) if op=='CI' else ('dec',g.PHYS[a]) if zero is False else ('none',))
        extra=int(zero is False)
        dest=-1 if op=='CH' else edges[i][1][extra]
        target=None if op=='CH' else frame(dest,extra,effect)
        state=frame(i)
        duration=[0]*13
        moved=False
        for tick in range(700):
            if moved and (state[0]==254 if target is None else g.match(state,target)):
                break
            reference,ref_moved=rt.step(state,branch,[])
            state,step,vector,_=g.symbolic_step(T,branch,state)
            assert state==reference and step==ref_moved
            moved |= step
            duration=[a+b for a,b in zip(duration,vector)]
        else:
            raise AssertionError((i,zero))
        assert min(duration)>=0 and duration[1]>0
        if target is None:
            assert tick==3
        maxima=list(map(max,maxima,duration))
        records.append([i,zero,dest,tick,duration])
assert len(records)==8804
out=(json.dumps(dict(cases=len(records),maxima=maxima,records=records),separators=(',',':'))+'\n').encode()
(here/'dispatch-durations.json').write_bytes(out)
print(len(records),maxima,hashlib.sha256(out).hexdigest())