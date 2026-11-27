from pathlib import Path
import json,hashlib
here=Path(__file__).resolve().parent
base=here.parent/'pra243'/'native'
fold=here.parent/'pra243-fold'
proof=json.loads((fold/'champion.json').read_bytes())
assert proof['states']==241 and proof['table_sha256']=='7da395ee134e50b7c323fdb335e220ffbd5193a61f1469546e95094b849eaf33'
raw=(fold/'champion.tm').read_bytes();assert hashlib.sha256(raw).hexdigest()==proof['table_sha256']
(here/'machine.tm').write_bytes(raw);edit={(q,b):(w,'L'if d<0 else'R',t)for q,b,w,d,t in proof['effective_edits']};out=[]
for l in (base/'machine.native.tm').read_text().splitlines():
 if not l or l.startswith('#!'):continue
 q,b,w,d,t=l.split();q,b=int(q),int(b)
 a=edit.get((q,b),(int(w),d,int(t)))
 out.append(' '.join(map(str,(q,b,*a))))
(here/'edited-native.tm').write_bytes(('\n'.join(out)+'\n').encode())
