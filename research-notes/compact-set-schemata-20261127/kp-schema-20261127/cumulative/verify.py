from pathlib import Path
import hashlib,json,sys
variant=sys.argv[1] if len(sys.argv)>1 else 'hull'
assert variant in ('hull','shallow')
folder=Path(__file__).resolve().parent
data=json.loads((folder/(variant+'-init.json')).read_text())
spec=json.loads((folder/(variant+'-rules.json')).read_text())
receipt=next(r for r in json.loads((folder/'receipt.json').read_text()) if r['variant']==variant)
raw=(folder/(variant+'.tm')).read_bytes()
assert hashlib.sha256(raw).hexdigest()==receipt['sha256']
n=receipt['states'];T={}
for line in raw.decode().splitlines():
 q,b,w,d,t=line.split();key=int(q),int(b)
 assert key not in T and d in ('R','L') and w in '01' and 0<=int(t)<=n
 T[key]=int(w),1 if d=='R' else -1,int(t)
assert set(T)=={(q,b) for q in range(n) for b in (0,1)}
heads=[r['name'] for r in spec['rules']]
assert len(set(heads))==len(heads)==47
assert {'cumulative-exact-witness-pools','set-induction-rule','extensionality','infinity'} <= set(heads)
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

mask=(folder/(variant+'-mask.bin')).read_bytes()
mapping=json.loads((folder/(variant+'-map.json')).read_text())
def check_square(m,dense):
    if not any(m) or set(m)!={0,1}:raise ValueError('mask')
    if set(q for q in mapping if q>=0)!=set(range(n)) or mapping[0]!=0:raise ValueError('map')
    lines=(folder/(variant+'-raw.tm')).read_text().splitlines()
    assert len(m)==len(lines)==2*len(mapping)
    halt=0
    for i,line in enumerate(lines):
        q,b,w,d,t=line.split()
        q,b,w,t=map(int,(q,b,w,t));assert 2*q+b==i
        if not m[i]:continue
        dest=n if t==len(mapping) else mapping[t]
        if dest<0 or dense[mapping[q],b]!=(w,1 if d=='R' else -1,dest):raise ValueError('square')
        halt+=dest==n
    assert halt==1
check_square(mask,T)
mut=T.copy();w,d,t=mut[0,0];mut[0,0]=(1-w,d,t)
for m,tab in [(mask,mut),(bytes(len(mask)),T)]:
    try:check_square(m,tab)
    except ValueError:pass
    else:raise AssertionError('accepted negative control')
print('covered',sum(mask),'negative controls',2)
