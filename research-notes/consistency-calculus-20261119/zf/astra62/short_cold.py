from pathlib import Path
import json
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'cold_prefix.py')};exec((root/'cold_prefix.py').read_text(encoding='utf-8-sig').split('out={}')[0],ns)
globals().update({k:ns[k] for k in ['base','ENTRY','symbol_bits','inputs','region']})
warm7={bs%256 for bs,n in inputs if n>=8}
q=h=0;tape=set();out=[]
for tick in range(44442):
    if q==206:break
    if q==ENTRY:
        bits=[int(h+j in tape) for j in range(49)]
        if symbol_bits(bits)%256 not in warm7:
            hh=h;qq=q;trace=[];t=tape.copy()
            for _ in range(60):
                bb=int(hh in t);ww,dd,qq2=base[qq,bb];trace.append([qq,bb,hh-h,ww,dd,qq2])
                if ww:t.add(hh)
                else:t.discard(hh)
                qq=qq2;hh+=dd
                if qq not in region:break
            out.append({'tick':tick,'prefix':''.join(map(str,bits[:16])),'decoder':trace})
    b=int(h in tape);w,d,q=base[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
print(out)
(root/'short-cold-prefix.json').write_text(json.dumps(out,indent=2))

