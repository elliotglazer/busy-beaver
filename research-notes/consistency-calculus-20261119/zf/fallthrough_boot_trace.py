"""Bounded literal trace locating the first return-deletion boot divergence."""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
def read(p):
 return {(int(q),int(b)):(int(w),1 if d=='R'else -1,int(t))for q,b,w,d,t in(l.split()for l in p.read_text().splitlines()if l.strip())}
labels=[q for q in range(210)if q not in{126,178}]
base={(labels[q],b):(w,d,labels[t])for(q,b),(w,d,t)in read(R/'baseline/data/zf207.tm').items()}
receipt=json.loads((R/'mp-fallthrough206-receipt.json').read_text());inv={v:int(k)for k,v in receipt['native_to_dense'].items()}
candidate={(inv[q],b):(w,d,inv[t])for(q,b),(w,d,t)in read(R/'mp-fallthrough206.tm').items()}
oldrows=json.loads((R/'zf-source-sites.json').read_text());newrows=json.loads((R/'mp-fallthrough206.sites.json').read_text())
physical=[6,2,0,4,3,7,8,5,1]
def parse(h,ones,rows):
 site=next(((i,p,op,a)for i,(p,op,a)in enumerate(rows)if all(int(b)==int(h+j in ones)for j,b in enumerate(p))),None)
 if site is None:return {'decode':'none'}
 i,p,op,a=site
 tail=sorted(j for j in ones if j>=h+len(p))
 out={'pc':i,'path':p,'op':[op,a],'head':h,'ones':len(ones),'left_marker':h-1 in ones}
 if not tail:return out
 header=tail[0];out['header_offset']=header-h
 end=max(ones);cur=header+1;values=[]
 while cur<end:
  if cur in ones:out['malformed_at']=cur-h;break
  cur+=1;n=0
  while cur in ones:n+=1;cur+=1
  if n==0:out['malformed_at']=cur-h;break
  values.append(n-1)
 out['physical_fields']=values
 out['gap_at_least_48']=header-h>=48
 if len(values)>=9:out['logical_regs']=[values[j]for j in physical]
 out['complete_frame']=bool(h-1 in ones and not any(j<h-1 for j in ones)and header-h>=48 and len(values)>=10 and 'malformed_at'not in out)
 return out
q=h=0;ones=set();last_entry=None
for tick in range(60000):
 if q==74:last_entry={'tick':tick,**parse(h,ones,oldrows),'absolute_ones':sorted(ones)}
 bit=int(h in ones)
 if base[q,bit]!=candidate.get((q,bit)):
  divergence={'tick':tick,'state':q,'head':h,'read':bit,'old_action':base[q,bit],'new_action':candidate.get((q,bit)),'absolute_ones':sorted(ones),'previous_decoder_entry':last_entry};break
 w,d,q=base[q,bit]
 if w:ones.add(h)
 else:ones.discard(h)
 h+=d
else:raise RuntimeError('no divergence')
traces={}
for label,T,rows,limit in [('old',base,oldrows,58616),('fallthrough',candidate,newrows,44441)]:
 q=h=0;ones=set();entries=[];first_complete=None
 for tick in range(limit+1):
  if q==74:
   entry={'tick':tick,**parse(h,ones,rows)}
   entries.append(entry)
   if entry.get('complete_frame') and first_complete is None:first_complete=entry
  if q==209 or tick==limit:break
  w,d,q=T[q,int(h in ones)]
  if w:ones.add(h)
  else:ones.discard(h)
  h+=d
 traces[label]={'end_tick':tick,'state':q,'head':h,'absolute_ones':sorted(ones),'first_complete_frame':first_complete,'entry_count':len(entries),'entries':entries}
out={'first_literal_divergence':divergence,'traces':traces,'frame_parser_scope':'Literal fixed source address followed by zero gap >=48, unary physical fields, marker and no earlier nonblank cells. Diagnostic, not replacement for full source theorem.'}
(R/'fallthrough-boot-trace.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'first_literal_divergence':divergence,'summary':{k:{x:v for x,v in t.items()if x!='entries'}for k,t in traces.items()}},indent=2))
