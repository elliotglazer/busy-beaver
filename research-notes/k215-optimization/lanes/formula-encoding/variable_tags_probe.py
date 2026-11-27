from pathlib import Path
import sys,json,collections
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H/'pa196-backend'))
import baseline as p
raw=(p.HERE/'pa-round2-0-0-h5swap.json').read_bytes();t=p.s.tree(json.loads(raw));w=p.flat(t);iw=p.flat(p.mac['I']);found=[];i=0
while i<len(w):
 if w[i:i+len(iw)]!=iw:i+=1;continue
 j=i+len(iw)
 while j<len(w)and w[j]==('CI',1):j+=1
 found.append([i,j,j-i-len(iw)]);i=j
print('Iwidth',len(iw),'count',len(found),'tags',collections.Counter(x[2]for x in found));print(found)
for lo,hi,n in found:p.sp.closed_forest(t,lo,hi)
print('All constructor blocks closed')
