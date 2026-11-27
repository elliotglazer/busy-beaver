"""Bounded scan witnesses within the freshening configuration blocks."""
from pathlib import Path
import importlib.util,json,hashlib
from datetime import datetime,timezone
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('fresh',HERE/'bounded-native-freshening.py')
f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)

def scan(cfg,a,b,m):
 frames=cfg[0]
 rows=[(0,0,0,0)]
 for i,fr in enumerate(frames,1):
  _,count,ja,jb=rows[-1]
  if fr[1]==3:
   label=f.unpair(fr[0]//4)[1]
   count+=1
   if label==a:ja=i
   if label==b:jb=i
  rows.append((i,count,ja,jb))
 assert all(0<=z<=m for row in rows for z in row)
 packed=sum(z<<(m*(4*i+j)) for i,row in enumerate(rows) for j,z in enumerate(row))
 assert packed.bit_length()<=6*m*m
 for i,row in enumerate(rows):
  assert tuple((packed>>(m*(4*i+j)))&((1<<m)-1) for j in range(4))==row
 return rows,packed

forms=[f.F,('R',1,2),('Q',1,('R',1,2)),('Q',1,('Q',1,('R',1,2))),('Q',1,('I',('Q',2,('R',1,2)),('R',1,2))),('I',('Q',1,('R',1,2)),('Q',2,('R',1,2)))]
checks=0;packed_traces=0;negative=0;maxbits=0
for form in forms:
 c=f.enc(form);h=7
 b,m,trace=f.run(c,h)
 blocks=[]
 for cfg in trace:
  if cfg[0]:
   n=cfg[0][-1][0];a,bq=f.unpair(n//4) if n>1 else (0,0)
  else:n=0;a=bq=0
  rows,p=scan(cfg,a,bq,m)
  _,count,ja,jb=rows[-1]
  assert count==sum(fr[1]==3 for fr in cfg[0])
  for v,j in ((a,ja),(bq,jb)):
   matches=[i for i,fr in enumerate(cfg[0],1) if fr[1]==3 and f.unpair(fr[0]//4)[1]==v]
   assert j==(max(matches) if matches else 0)
  if cfg[0] and cfg[0][-1][1]==0 and n>1:
   nxt=f.step(cfg,h)
   if n%4==2:assert nxt[0][-2][4]==h+count
   elif n%4 in (1,3):
    aa=cfg[0][ja-1][4] if ja else a
    bb=cfg[0][jb-1][4] if jb else bq
    assert nxt[1]==4*f.pair(aa,bb)+n%4
  checks+=1
  if m<=8:
   main=f.pack(cfg,m)
   assert main.bit_length()<=16*m**3
   block=main+(p<<(16*m**3))
   assert block.bit_length()<=32*m**3
   blocks.append(block)
  if count:
   assert count+1!=sum(fr[1]==3 for fr in cfg[0]);negative+=1
 if blocks:
  width=32*m**3
  full=sum(v<<(width*i) for i,v in enumerate(blocks))
  assert full.bit_length()<=256*m**4
  maxbits=max(maxbits,full.bit_length());packed_traces+=1
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_FRESHENING_SCAN_WITNESS_PASS','scan_tables':checks,'tiny_complete_augmented_traces':packed_traces,'wrong_count_negative_controls':negative,'max_packed_trace_bits':maxbits,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Small exact scan/packing diagnostics, not a T theorem.'}
(HERE/'bounded-freshening-scan-check.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out))