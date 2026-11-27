"""Construct AX fallthrough into MP, protecting its gate with a terminal Push."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'split_price.py')}
exec((root/'split_price.py').read_text(encoding='utf-8-sig').split('def run(protect_fail,keepzero):')[0],ns)
globals().update({k:ns[k] for k in ['base','source','prefix','patch','push','donor','entry','labels']})
T=dict(base)
patch(T,prefix(4221),(1,1,push))
addr=prefix(4302)[:-3]
patch(T,addr,(1,1,donor))
states=set();todo=[0]
while todo:
    q=todo.pop()
    if q in states or q==206:continue
    states.add(q);todo.extend(T[q,b][2] for b in (0,1))
names={q:i for i,q in enumerate(sorted(states))};names[206]=len(states)
literal=''.join(f'{names[q]} {b} {w} {"R" if d==1 else "L"} {names[t]}\n' for (q,b),(w,d,t) in sorted(T.items()) if q in states)
(root/'ax-implicit-mp.tm').write_bytes(literal.encode())
rows=[]
for idx,(p,op,arg) in enumerate(source):
    if idx==4221:
        pp=prefix(4302)[:-2]
        rows.extend([[p+r[len(pp):],o,n] for r,o,n in source if r.startswith(pp)])
    elif idx==4302:
        pp=prefix(4206)[:-1]
        rows.extend([[addr+r[len(pp):],o,n] for r,o,n in source if r.startswith(pp)])
    elif not (4302<=idx<4328):
        rows.append([p,op,arg])
(root/'ax-implicit-mp.sites.json').write_text(json.dumps(rows,separators=(',',':')))
report={'states':len(states),'sha256':hashlib.sha256(literal.encode()).hexdigest(),'decoder_entry':names[entry],'source_instructions':len(rows),'base_names':names,'source_sha256':hashlib.sha256((root/'ax-implicit-mp.sites.json').read_bytes()).hexdigest()}
(root/'ax-implicit-mp-receipt.json').write_text(json.dumps(report,indent=2))
print({k:v for k,v in report.items() if k!='base_names'})

