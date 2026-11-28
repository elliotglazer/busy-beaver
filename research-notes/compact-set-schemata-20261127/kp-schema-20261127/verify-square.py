from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
def sha(data):
 return hashlib.sha256(data).hexdigest()
def read_table(name):
 rows=[]
 for line in (root/name).read_text().splitlines():
  q,b,w,d,t=line.split()
  if (int(q),int(b))!=divmod(len(rows),2) or w not in ('0','1') or d not in ('L','R'):raise ValueError('malformed row')
  rows.append((int(w),d,int(t)))
 if len(rows)%2 or any(not 0<=t<=len(rows)//2 for _,_,t in rows):raise ValueError('shape')
 return rows
raw=read_table('open-raw.tm');dense=read_table('open.tm')
mask=(root/'open-mask.bin').read_bytes()
mapping=json.loads((root/'open-map.json').read_text())
def check(mask,table):
 if sha(mask)!='11c5f8d6fe177c94dc6341b46a0652216442c763155c81c4e524a90b3352aa04':raise ValueError('mask digest')
 if len(raw)!=len(mask) or len(raw)!=2*len(mapping) or set(mask)!={0,1}:raise ValueError('mask shape')
 n=len(table)//2
 if mapping[0]!=0 or {q for q in mapping if q>=0}!=set(range(n)):raise ValueError('image')
 halt_rows=0
 for i,live in enumerate(mask):
  source=mapping[i//2];b=i%2
  if (source>=0)!=bool(mask[i//2*2] or mask[i//2*2+1]):raise ValueError('control liveness')
  if not live:continue
  w,d,t=raw[i];dest=n if t==len(mapping) else mapping[t]
  if dest<0 or table[2*source+b]!=(w,d,dest):raise ValueError('transition square')
  halt_rows+=dest==n
 if not halt_rows:raise ValueError('no halt edge')
 return halt_rows
assert sha((root/'open-raw.tm').read_bytes())=='8875d6a845307f05bb32657b99b1a9de80f46a58a2982585d8792013538de523'
assert sha((root/'open-map.json').read_bytes())=='225782d822e929140f8cfcad4b6009206c33ba504ed554fbbe8c340cdb616372'
assert sha((root/'open.tm').read_bytes())=='476c5b6f52248274005d93132407fc9311bfbbd44cf108660e0f805dc5462a61'
halt_rows=check(mask,dense)
assert mask[0]==1
corrupt=dense.copy();w,d,t=corrupt[0];corrupt[0]=1-w,d,t
for m,tab,reason in [(mask,corrupt,'transition square'),(bytes(len(mask)),dense,'mask digest')]:
 try:check(m,tab)
 except ValueError as exc:
  if str(exc)!=reason:raise
 else:raise ValueError('negative control accepted')
receipt=dict(raw_controls=len(mapping),covered_controls=sum(q>=0 for q in mapping),covered_rows=sum(mask),dense_controls=len(dense)//2,covered_halt_rows=halt_rows,corrupted_write='rejected by transition square',empty_mask='rejected by pinned mask digest')
print(json.dumps(receipt))
