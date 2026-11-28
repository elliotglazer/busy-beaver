from pathlib import Path
import hashlib,json
folder=Path(__file__).resolve().parent
data=json.loads((folder/'winner-init.json').read_text())
spec=json.loads((folder/'open-rules.json').read_text())
receipt=next(r for r in json.loads((folder/'receipt.json').read_text()) if r['variant']=='open')
raw=(folder/'open.tm').read_bytes()
assert hashlib.sha256(raw).hexdigest()==receipt['sha256']
n=receipt['states'];T={}
for line in raw.decode().splitlines():
 q,b,w,d,t=line.split();key=int(q),int(b)
 assert key not in T and d in ('R','L') and w in '01' and 0<=int(t)<=n
 T[key]=int(w),1 if d=='R' else -1,int(t)
assert set(T)=={(q,b) for q in range(n) for b in (0,1)}
heads=[r['name'] for r in spec['rules']]
assert len(set(heads))==len(heads)==48
assert set(heads)&{'weak-union','set-induction-rule','strong-bounded-collection','extensionality','infinity'}=={'weak-union','set-induction-rule','strong-bounded-collection','extensionality','infinity'}
assert not set(heads)&{'empty-set','power-set','pairing','foundation','separation'}
def bits(t):
 if isinstance(t,str):return [t]
 tag,*args=t
 if tag in ('Z','F'):return [0]
 out=[1]+list(map(int,receipt['tags'][tag]))
 for i,a in enumerate(args):
  if i<len(args)-1:out.append(1)
  out.extend(bits(a))
 return out
assert bits(spec['goal'])==data['goal']
codes={v:k for k,v in data['codes'].items()};assert len(codes)==len(data['codes'])
assert not any(a!=b and b.startswith(a) for a in codes for b in codes)
assert data['rom']==''.join(data['records'])
assert len(data['records'])==len(spec['rules'])
primitive=0
for r,encoded in zip(spec['rules'],data['records']):
 terms=[bits(t) for t in [r['head'],*r['premises']]]
 names=list(dict.fromkeys(x for t in terms for x in t if isinstance(x,str)))
 def render(t):return [str(a) if isinstance(a,int) else 'C'+str(len(names)-1-names.index(a)) for a in reversed(t)]
 expected=['P']*len(names)+render(terms[0])+['Q']
 for t in reversed(terms[1:]):expected+=render(t)+['G']
 expected+=['E'];actual=[];buf=''
 for b in encoded:
  buf+=b
  if buf in codes:
   op=codes[buf];actual+=list(op) if set(op)<=set('01') else [op];buf=''
 assert not buf and actual==expected,r['name']
 primitive+=len(actual)
q=h=0;ones=set()
for _ in range(data['steps']):
 w,d,q=T[q,int(h in ones)]
 if w:ones.add(h)
 else:ones.discard(h)
 h+=d
assert q==data['entry']
expected=[b for sym in data['initial'] for b in (sym>>1,sym&1)]
assert h==receipt['startup']['head'] and all(int(h+i in ones)==v for i,v in enumerate(expected))
assert not ({h-1,h-2}&ones) and not any(x>=h+len(expected) for x in ones)
assert len([x for x in ones if x<h-2])==receipt['startup']['leftExteriorOnes']
print(json.dumps(dict(states=n,rows=len(T),rules=len(heads),decoded_operations=primitive,rom_bits=len(data['rom']),literal_boot_steps=data['steps'],head=h,sha256=receipt['sha256'])))
