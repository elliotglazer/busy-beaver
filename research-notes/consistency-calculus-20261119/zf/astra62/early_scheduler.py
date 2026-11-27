from pathlib import Path
import json
root=Path(__file__).resolve().parent
ns={'__file__':str(root.parent/'fallthrough_boot_trace.py')}
exec((root.parent/'fallthrough_boot_trace.py').read_text().split('q=h=0;ones=set();last_entry=None')[0],ns)
tab=ns['read'](root/'ax-implicit-mp.tm')
rows=json.loads((root/'ax-implicit-mp.sites.json').read_text())
entry=json.loads((root/'ax-implicit-mp-receipt.json').read_text())['decoder_entry']
pmap={r[0]:(i,r) for i,r in enumerate(rows)}
def find(h,ones):
    p=''
    for j in range(45):
        p+=str(int(h+j in ones))
        if p in pmap:return pmap[p]
    return None,None
q=h=0;tape=set();events=[]
for tick in range(150001):
    if (q,0) not in tab:break
    if q==entry:
        i,r=find(h,tape)
        if i is not None:
            f=ns['parse'](h,tape,[r])
            if 'logical_regs' in f:
                events.append([tick,i,h,f['header_offset'],f['logical_regs'],sorted(tape)])
    w,d,q=tab[q,int(h in tape)]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
(root/'implicit-early-boundaries.json').write_text(json.dumps({'tick':tick,'last_sites':[e for e in events if e[1]==25]},indent=2))
print([e[:5] for e in [e for e in events if e[1]==25]])

