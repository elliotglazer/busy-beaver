from pathlib import Path
import json
root=Path(__file__).resolve().parent
old=root.parent
ns={'__file__':str(old/'fallthrough_boot_trace.py')}
exec((old/'fallthrough_boot_trace.py').read_text().split('q=h=0;ones=set();last_entry=None')[0],ns)
p,op,a=ns['newrows'][25]
entry=json.loads((old/'mp-fallthrough206-receipt.json').read_text())['native_to_dense']['74']
reports=[]
for f in sorted(root.glob('split-1-*.tm')):
    entry=next(r['decoder_entry'] for r in json.loads((root/'split-prices.json').read_text()) if r['table']==f.name)
    table=ns['read'](f)
    q=h=0; ones=set(); found=None; visits=[]
    for tick in range(250001):
        if q==entry and all((h+i in ones)==(b=='1') for i,b in enumerate(p)):
            frame=ns['parse'](h,ones,[(p,op,a)])
            if len(visits)<25: visits.append([tick,frame.get('header_offset'),frame.get('logical_regs')])
            if frame.get('complete_frame') and frame.get('logical_regs')==[2,0,0,0,0,0,0,0,0]:
                found=dict(tick=tick,head=h,ones=sorted(ones),physical=frame['physical_fields'],gap=frame['header_offset'])
                break
        if (q,0) not in table: break
        w,d,q=table[q,int(h in ones)]
        if w: ones.add(h)
        else: ones.discard(h)
        h+=d
    reports.append(dict(table=f.name,found=found,limit=250000,visits=visits))
(root/'split-startup.json').write_text(json.dumps(reports,indent=2))
print([(v['table'], None if v['found'] is None else [v['found']['tick'],v['found']['gap']]) for v in reports])

