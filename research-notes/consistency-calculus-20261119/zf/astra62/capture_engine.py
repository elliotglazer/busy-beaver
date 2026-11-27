"""Capture guaranteed local tape windows for every unaccelerated symbolic engine access."""
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import json,time
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'implicit_physical.py')}
top=(root/'implicit_physical.py').read_text(encoding='utf-8-sig').split("code=(old/'check_mp_fallthrough.py')")[0]
exec(top,ns)
reverse={v:k for k,v in ns['dense2native'].items()}
rt=ns['rt']; step=ns['step'];tab=ns['T']
windows=defaultdict(set);excluded=set();samples=0
cap=12
@lru_cache(maxsize=100000)
def bits(ss,left=False):
    out=[]
    for x in ss:
        if x[0]=='x':break
        if x[0]=='b':out.append(x[1])
        else:
            out.extend([x[1]]*min(cap-len(out),x[3]))
            if x[2] and len(out)<cap:break
        if len(out)>=cap:break
    else:
        if left:out.extend([0]*(cap-len(out)))
    return tuple(out[:cap])
def take(q,b,L,R):
    lv=bits(L,True);rv=bits(R)
    if not rv:rv=(b,)
    assert rv[0]==b
    win=lv[::-1]+rv
    key=reverse[q],b
    windows[key].add((len(lv),sum(bit<<i for i,bit in enumerate(win)),len(win)))
def trace(state,br,used):
    q,l,L,R=state
    if not l and R[0][0]=='b':
        take(q,R[0][1],L,R)
    elif not l and R[0][0]=='x' and rt['oracle'](q,br,R[0][1]) is None:
        take(q,0,L,R)
    else:
        ss=L if l else R
        if ss and ss[0][0]=='r':
            bit=ss[0][1]
            if tab.get((q,bit),()) in [(0,-1 if l else 1,q),(1,-1 if l else 1,q)]:
                excluded.add((reverse[q],bit))
    return step(state,br,used)
ns['step']=trace
code=(root.parent/'check_mp_fallthrough.py').read_text().split('import source_language as s\n')[1].split("(R/(stem+'-interior.json'))")[0]
exec(code,ns)
assert ns['runtime']['status']=='PASS'
oracle=json.loads((ns['upstream']/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())['rows']
excluded.update((reverse[v['q']],v['read']) for v in oracle)
out={'cap':cap,'windows':[[q,b,list(sorted(v))] for (q,b),v in sorted(windows.items()) if (q,b) not in excluded],'excluded':list(sorted(excluded))}
(root/'warm-engine-windows.json').write_text(json.dumps(out,separators=(',',':')))
print(len(out['windows']),sum(len(v) for q,b,v in out['windows']),len(excluded))

