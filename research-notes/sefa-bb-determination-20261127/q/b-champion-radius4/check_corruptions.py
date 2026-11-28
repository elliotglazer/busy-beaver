"""Check the saved invariant without recomputing reachability; exercise four semantic mutations."""
from pathlib import Path
import json
import hashlib

lane = Path(__file__).resolve().parent
donor = lane.parent / 'b-bb100000-20261127'
def read_rows(path):
    rows = []
    for index, raw in enumerate(path.read_text().splitlines()):
        state,bit,write,direction,dest=raw.split()
        if (int(state),int(bit)) != divmod(index,2):
            raise ValueError('row order')
        rows.append((int(write),direction,int(dest)))
    return rows

def check(old, new, mapping, windows, phase):
    n = len(old)//2
    m = len(new)//2
    if len(mapping)!=n+1 or mapping[0]!=0 or mapping[-1]!=m or set(mapping[:-1])!=set(range(m)):
        raise ValueError('mapping')
    if not windows[0]&1 or windows[phase]!=(1<<512)-1:
        raise ValueError('seed')
    for state,mask in enumerate(windows):
        while mask:
            low=mask&-mask
            patch=low.bit_length()-1
            mask ^= low
            bit=(patch>>4)&1
            write,direction,target=old[2*state+bit]
            if new[2*mapping[state]+bit]!=(write,direction,mapping[target]):
                raise ValueError('transition')
            if target!=n:
                mid=(patch & 495) | (write<<4)
                a=((mid<<1)&511) if direction=='R' else mid>>1
                b=a | (1 if direction=='R' else 256)
                if not windows[target]>>a&1 or not windows[target]>>b&1:
                    raise ValueError('closure')

old=read_rows(donor/'q_small.tm')
new=read_rows(lane/'q75239.tm')
mapping=json.loads((lane/'map.json').read_bytes())
raw=(lane/'windows.bin').read_bytes()
windows=[int.from_bytes(raw[i:i+64],'little') for i in range(0,len(raw),64)]
assert len(windows)==len(old)//2
phase=json.loads((donor/'q_small.json').read_bytes())['layout']['phase']
check(old,new,mapping,windows,phase)
results={}
def reject(label,reason):
    try:
        check(old,new,mapping,windows,phase)
    except ValueError as exc:
        assert str(exc)==reason,(label,exc)
        results[label]=reason
    else:
        raise AssertionError(label)

w,d,t=new[0]
new[0]=(1-w,d,t)
reject('flip initial write','transition')
new[0]=(w, 'L' if d=='R' else 'R',t)
reject('reverse initial move','transition')
new[0]=(w,d,t)
save=windows[phase];windows[phase]&=~(1<<511)
reject('remove canonical entry window','seed');windows[phase]=save
ow,od,ot=old[0]
next_patch=((ow<<5)&511) if od=='R' else ow<<3
assert ot not in (0,phase)
save=windows[ot];windows[ot]&=~(1<<next_patch)
reject('remove required blank successor window','closure');windows[ot]=save
save=mapping[-1];mapping[-1]=0
reject('identify terminal with start','mapping');mapping[-1]=save
receipt={'nominal':'PASS','required_rejections':results,'window_sha256':hashlib.sha256(raw).hexdigest()}
(lane/'corruptions.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt)
