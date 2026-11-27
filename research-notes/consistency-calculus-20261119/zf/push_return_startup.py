"""Bounded exact blank-start search for the normalized counter-two frame."""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'fallthrough_boot_trace.py')}
exec(compile((R/'fallthrough_boot_trace.py').read_text().split('q=h=0;ones=set();last_entry=None')[0],'reviewed_frame_parser','exec'),ns)
read,parse=ns['read'],ns['parse']
receipt=json.loads((R/'push-return207-receipt.json').read_text());inv={v:int(k)for k,v in receipt['native_to_dense'].items()}
T={(inv[q],b):(w,d,inv[t])for(q,b),(w,d,t)in read(R/'push-return207.tm').items()}
rows=json.loads((R/'push-return207.sites.json').read_text())
q=h=0;ones=set();checkpoints=[];match=None
for tick in range(250001):
 if q==74:
  frame=parse(h,ones,rows)
  if frame.get('pc')==25 and 'logical_regs'in frame:
   checkpoints.append({'tick':tick,**frame})
   if frame.get('complete_frame')and frame['logical_regs']==[2,0,0,0,0,0,0,0,0]:
    match={'tick':tick,'native_state':q,'head':h,'absolute_ones':sorted(ones),**frame};break
 if q==209 or tick==250000:break
 w,d,q=T[q,int(h in ones)]
 if w:ones.add(h)
 else:ones.discard(h)
 h+=d
out={'status':'NORMALIZED_COUNTER_TWO_FRAME'if match else'HALTED'if q==209 else'BOUNDED_NO_MATCH','step_bound':250000,'actual_steps':tick,'matching_frame':match,'checkpoints':checkpoints,'table_sha256':hashlib.sha256((R/'push-return207.tm').read_bytes()).hexdigest()}
(R/'push-return207-startup.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items()if k!='checkpoints'},indent=2))
