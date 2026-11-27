"""Independent finite contracts for PRA243 source/Horn review. No producer imports."""
from pathlib import Path
import json,re,hashlib,math,time,datetime
OWN=Path(__file__).resolve().parent;ROOT=OWN.parents[1];began=time.monotonic()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
mp=ROOT/'lanes/pra-lean/pra243-source-horn-comparison.json'
assert sha(mp)=='3ff7e3f1a1a6f066221fee639844b1d8832f892b29687cfae1b5fffa3f01c7e0'
m=json.loads(mp.read_text());pins={}
def walk(z):
 if isinstance(z,dict):
  if 'path'in z and 'sha256'in z:
   p=ROOT/z['path'];assert sha(p)==z['sha256'],str(p)
   if 'bytes'in z:assert p.stat().st_size==z['bytes'],str(p)
   pins[z['path']]=z['sha256']
  for v in z.values():walk(v)
 elif isinstance(z,list):
  for v in z:walk(v)
walk(m)
text=(ROOT/m['meaning']['path']).read_text(encoding='utf-8')
horn=text.split('namespace Horn',1)[1].split('end Horn',1)[0]
body=horn.split('inductive Derivation : Nat',1)[1].split('where',1)[1]
blocks=re.findall(r'(?ms)^  \| (\w+)(.*?)(?=^  \| |\Z)',body)
assert [x[0]for x in blocks]==['assoc','zero','left','right','iterBase','iterStep','commonOrigin','composeFirst','composeSecond','pairExt','iterUnique','mp']
const={'zero':0,'succ':5,'left':1,'right':9}
arity={x:2 for x in ['compose','pairing','iterate','equal','imp']}
const['identity']=('pairing',1,9);const['base']=('pairing',0,const['identity']);const['advance']=('pairing',('compose',5,1),9)
def parse(src):
 toks=re.findall(r'[A-Za-z][A-Za-z0-9]*|\d+|[()]',src);i=0
 def go():
  nonlocal i
  t=toks[i];i+=1
  if t=='(':
   x=go();assert toks[i]==')';i+=1;return x
  if t in arity:return(t,go(),go())
  if t in const:return const[t]
  if t.isdigit():return int(t)
  assert t in 'abc',t;return t
 x=go();assert i==len(toks),(i,toks);return x
schemas={name:parse(src.split(': Derivation',1)[1])for name,src in blocks[:-1]}
assert re.sub(r'\s+',' ',blocks[-1][1]).count('Derivation')==3
# Every schema consists only of zero, one or two equation antecedents and one equation conclusion.
profiles={}
for name,f in schemas.items():
 n=0
 while f[0]=='imp':
  assert f[1][0]=='equal';n+=1;f=f[2]
 assert f[0]=='equal'and n<=2;profiles[name]=n
assert profiles=={'assoc':0,'zero':0,'left':0,'right':0,'iterBase':0,'iterStep':0,'commonOrigin':2,'composeFirst':1,'composeSecond':1,'pairExt':2,'iterUnique':2}
def pair(a,b):return(a+b)*(a+b+1)//2+b
def E(a,b):return 4*pair(a,b)+2
def I(a,b):return 4*pair(a,b)
def val(f,env):
 if type(f)is int:return f
 if type(f)is str:return env[f]
 op,a,b=f;v=4*pair(val(a,env),val(b,env));return v+{'compose':0,'pairing':3,'iterate':2,'equal':2,'imp':0}[op]
def inst(name,**env):return val(schemas[name],env)
# The exact two-MP Horn proof of dummy2, using actual parsed constructors.
u=4*pair(1,3);q=inst('left',a=0,b=0);assert q==E(u,0)
r=inst('commonOrigin',a=0,b=0,c=u);assert r==I(q,I(q,E(0,0)))
assert E(0,0)==2 and E(0,5)==82 and I(82,1)==13948 and I(0,0)==0
assert 4*pair(0,5)+3!=82 and I(82,0)!=13948
# Numerical sanity for the decrease/alias rules and exact pure enumeration equations.
def decode(n):
 s=(math.isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
def parse_num(n):
 q,rest=decode(n)
 if q==0:return('shift',),rest
 if q==1:
  x,tail=decode(rest);return('mp',x),tail
 y,rest=decode(rest);x,tail=decode(rest);return('ax',q-2,x,y),tail
def enc(c,t):
 if c[0]=='shift':return pair(0,t)
 if c[0]=='mp':return pair(1,pair(c[1],t))
 return pair(c[1]+2,pair(c[3],pair(c[2],t)))
for n in range(4096):
 a,b=decode(n);assert pair(a,b)==n and a<=n and b<=n
 assert parse_num(n)[1]<=n
 if n>0 and n%4==0:
  a,b=decode(n//4);assert a<n and b<n
cs=[('shift',)]+[('mp',x)for x in range(3)]+[('ax',c,x,y)for c in range(3)for x in range(3)for y in range(3)]
for c in cs:
 for t in range(8):assert parse_num(enc(c,t))==(c,t)
assert pair(2,pair(0,pair(0,1)))==33
assert parse_num(enc(('ax',0,1,2),3))[0]!=('ax',0,2,1)
# A syntactic Horn shape is preserved by MP because positive implication encodings
# have residue0, equation encodings residue2, and pair is injective. Universality
# of this statement and least-Horn soundness are checked in the source review.
assert time.monotonic()-began<25
out={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PRA_SOURCE_HORN_FINITE_CONTRACTS_PASS_NOT_KERNEL','source_sha256':m['source']['sha256'],'manifest_sha256':sha(mp),'checker_sha256':sha(Path(__file__)),'unique_manifest_pins_checked':len(pins),'transitive_pin_records':len(m['transitive_bound_source_pins']),'schema_profiles':profiles,'dummy_proof':{'u':u,'left_instance':q,'common_origin_instance':r,'MP1':I(q,2),'MP2':2},'constants':{'falsum':82,'dummy':2,'bridge':13948,'zero_alias':0,'universal_candidate_minimum':33},'bounded_sanity':{'decode_pointer_decrease_cases':4096,'command_roundtrips':len(cs)*8},'negative_comparisons':['wrong_equation_tag','wrong_bridge_consequent','swapped_AX_fields'],'seconds':time.monotonic()-began,'scope':'Finite pins/schema/constant identities. The accompanying review supplies the conventional unbounded argument; no command-supplier re-audit or Lean claim.'}
p=OWN/'pra-source-horn-independent-check.json';p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(out));print('receipt_sha256',sha(p))
