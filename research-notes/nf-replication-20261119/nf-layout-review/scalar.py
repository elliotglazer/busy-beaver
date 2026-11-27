import json
from pathlib import Path
from os.path import commonprefix
root=Path(__file__).resolve().parent
source=json.loads((root.parent/'NF_AxCount_194/source.sites.json').read_bytes())
paths=[s[0] for s in source];lo,hi=2871,3138
def cover(lo,hi):
    r=[]
    for i in range(lo,hi):
        if r and paths[i].startswith(r[-1]):continue
        p=paths[i]
        for j in range(len(p)+1):
            if (not lo or not paths[lo-1].startswith(p[:j])) and (hi==len(paths) or not paths[hi].startswith(p[:j])):
                r.append(p[:j]);break
    return r
print(lo,hi,cover(lo,hi),source[lo],source[hi])
patches=cover(lo,hi)
res=[]
for p,k,x in source:
    if not any(p.startswith(t) for t in patches):res.append([p,k,x]);continue
    for t in patches:
        if p.startswith(t) and (not res or not res[-1][0].startswith(t)):
            res.extend([[t+'0','CD',6],[t+'1','CI',6]])
target=root/'no-scalar.sites.json'
target.write_text(json.dumps(res,separators=(',',':')))
print(len(res),[p for p,k,x in res if '000000' in p or k=='CI' and p.endswith('00000')][:4])
starts={}
for i,p in enumerate(paths):
    for j in range(len(p)+1):starts.setdefault(p[:j],i)
def advance(p):
    i=p.rfind('0')
    return p[:i]+'1' if i>=0 else ''
for t in patches:
    i=starts[t];p=paths[i];print('begin',i,p)
    for bit in ('0','1'):
        w=p;ans=[]
        while bit in w:
            w=w[:w.rfind(bit)];ans.append(starts[advance(w) if bit=='0' else w])
        print(bit,ans)
