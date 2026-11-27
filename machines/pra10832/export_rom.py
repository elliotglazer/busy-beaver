"""Dump prefix-template tokens without changing any rule or constructor code."""
from pathlib import Path
import json, rules as r
def tok(t):
    if isinstance(t,r.Pair): return [1]+tok(t.l)+tok(t.r)
    return [t]
spec={'rules':[{'name':n,'head':tok(h),'premises':[tok(p) for p in ps]} for n,h,ps in r.rules],
      'goal':tok(r.D(r.false))}
(Path(__file__).resolve().parent/'rom'/'spec.json').write_text(json.dumps(spec,separators=(',',':'))+'\n',encoding='ascii')
