"""Bounded executable source16 codec for the exact accepted Q218130 library.
This is a source-DAG checker, not a primitive proof certificate or a full-Q compiler.
The row format has no header; n, width, and root indices are explicit witnesses.
"""
from pathlib import Path
from functools import lru_cache
import hashlib,importlib.util,json,time
H=Path(__file__).resolve().parent;W=H.parents[2]
LIBRARY=W/'lanes/logical-basis/bb195-metatheory/native-as-domain-adjunction-certificate.json'
LIBRARY_PIN='4fb0f734f5223c29ac805526c7db62c170096b87ef70d753c4bc8571d52fd66c'
OLD95_PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
VALIDATOR_PIN='eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248'
raw=LIBRARY.read_bytes();assert hashlib.sha256(raw).hexdigest()==LIBRARY_PIN
CERT=json.loads(raw);TEMPLATES=CERT['templates'];TERMS=CERT['terms'];KIND_COUNT=130
assert len(TEMPLATES)==KIND_COUNT and max(len(s['parameters']) for s in TEMPLATES)<=6
oldp=W/'lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json';oldraw=oldp.read_bytes();assert hashlib.sha256(oldraw).hexdigest()==OLD95_PIN
OLD=json.loads(oldraw);assert TEMPLATES[:95]==OLD['templates'] and TERMS[:len(OLD['terms'])]==OLD['terms']
CALL,MP,GEN,AX=0,1,2,3
MIN_WIDTH=8;MIN_RADIX=256;ROW_FIELDS=16
MAX_ROWS=256;MAX_PACKET_BITS=1<<20;MAX_NUMERAL_BITS=65536;MAX_EVALUATIONS=20000;MAX_SECONDS=5.0
class Invalid(ValueError):pass
class Limit(RuntimeError):pass

def nat(x):return type(x) is int and x>=0

def require(ok,message):
 if not ok:raise Invalid(message)

class Evaluator:
 def __init__(self):self.started=time.monotonic();self.evaluations=0;self.max_bits=0
 def tick(self):
  self.evaluations+=1
  if self.evaluations>MAX_EVALUATIONS:raise Limit('evaluations')
  if time.monotonic()-self.started>MAX_SECONDS:raise Limit('time')
 def remember(self,x):
  require(nat(x),'natural numeral required')
  self.max_bits=max(self.max_bits,max(1,x.bit_length()))
  if self.max_bits>MAX_NUMERAL_BITS:raise Limit('numeral bits')
  return x
 def I(self,a,b):
  self.tick();self.remember(a);self.remember(b)
  if 2*max(a.bit_length(),b.bit_length(),1)+6>MAX_NUMERAL_BITS:raise Limit('constructor preflight')
  return self.remember(2*(a+b)*(a+b+1)+4*b)
 def Q(self,a,b):return self.remember(self.I(b,a)+2)
 def template(self,kind,args,expected=None):
  require(nat(kind) and kind<KIND_COUNT,'CALL kind range')
  s=TEMPLATES[kind];require(len(args)==len(s['parameters']),'CALL arity');require(all(nat(x) for x in args),'CALL naturals')
  env=dict(zip(s['parameters'],args))
  @lru_cache(None)
  def ev(j):
   self.tick()
   if j in env:return self.remember(env[j])
   t=TERMS[j]
   if t[0]=='NUM':return self.remember(t[1])
   require(t[0] in ('I','Q','R','E'),'foreign template variable')
   a,b=ev(t[1]),ev(t[2])
   if t[0]=='Q':return self.Q(a,b)
   return self.remember(self.I(a,b)+{'I':0,'R':1,'E':3}[t[0]])
  for a,b in s['guards']:require(ev(a)<=ev(b),'CALL order guard')
  for a,b in s['disequalities']:require(ev(a)!=ev(b),'CALL freshness guard')
  out=ev(s['output'])
  if expected is not None:require(out==expected,'CALL output')
  return out
 def primitive(self,kind,args):
  p=H/'packed-native-proof-q218-r00-v1.py';require(hashlib.sha256(p.read_bytes()).hexdigest()==VALIDATOR_PIN,'primitive validator pin')
  spec=importlib.util.spec_from_file_location('source130_private_primitive',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
  m.I=self.I
  require(kind in m.ARITY and len(args)==m.ARITY[kind],'AX head/arity')
  try:return m.ax_formula(kind,list(args)+[0]*(4-len(args)))
  except AssertionError as ex:raise Invalid('AX guard') from ex

AX_ARITY={1:2,2:3,3:3,4:3,5:2,6:3,7:2,8:3,9:4}
def row_shape(row,index,kind_count=KIND_COUNT):
 require(type(row) in (list,tuple) and len(row)==16 and all(nat(x) for x in row),'16 natural fields')
 tag,kind,f,p,q,g,*tail=row;args=tail[:6];arity=tail[6];reserved=tail[7:]
 require(not any(reserved),'reserved padding')
 if tag==CALL:
  require(kind<kind_count,'CALL kind range');require(p==q==g==0,'CALL unused fields')
  require(arity==len(TEMPLATES[kind]['parameters']),'CALL arity');require(not any(args[arity:]),'CALL unused arguments')
 elif tag==MP:
  require(kind==g==arity==0 and not any(args),'MP unused fields');require(p<index and q<index,'MP earlier premises')
 elif tag==GEN:
  require(kind==q==arity==0 and not any(args),'GEN unused fields');require(p<index,'GEN earlier premise')
 elif tag==AX:
  require(kind in AX_ARITY and arity==AX_ARITY[kind],'AX head/arity');require(p==q==g==0 and not any(args[arity:]),'AX unused fields')
 else:raise Invalid('source tag')
 return True

def roots_ok(n,roots):
 require(type(roots) in (tuple,list) and len(roots)==2 and all(nat(x) for x in roots),'two natural roots')
 require(roots[0]<n and roots[1]<=n,'source roots')

def encode(rows,width=None,roots=None,min_width=MIN_WIDTH,kind_count=KIND_COUNT):
 n=len(rows);require(1<=n<=MAX_ROWS,'bounded source length')
 for i,r in enumerate(rows):row_shape(r,i,kind_count)
 roots=(n-1,n) if roots is None else tuple(roots);roots_ok(n,roots)
 need=max(min_width,*(x.bit_length() for r in rows for x in r));width=need if width is None else width
 require(nat(width) and min_width<=width<=MAX_PACKET_BITS and width>=need,'source width')
 if width*16*n>MAX_PACKET_BITS:raise Limit('packet bits')
 value=0
 for j,x in enumerate(x for r in rows for x in r):value|=x<<(width*j)
 return {'n':n,'width':width,'root0':roots[0],'root1':roots[1],'value':value}

def decode(packet,min_width=MIN_WIDTH,kind_count=KIND_COUNT):
 require(type(packet) is dict and set(packet)=={'n','width','root0','root1','value'},'source witness fields')
 require(all(nat(x) for x in packet.values()),'natural source witnesses')
 n,w,value=packet['n'],packet['width'],packet['value'];roots=(packet['root0'],packet['root1'])
 require(1<=n<=MAX_ROWS and min_width<=w<=MAX_PACKET_BITS,'source length/width');roots_ok(n,roots)
 if 16*n*w>MAX_PACKET_BITS or value.bit_length()>MAX_PACKET_BITS:raise Limit('packet bits')
 require(value>>(16*n*w)==0,'nonzero high tail');mask=(1<<w)-1
 rows=[[(value>>(w*(16*i+j)))&mask for j in range(16)] for i in range(n)]
 for i,r in enumerate(rows):row_shape(r,i,kind_count)
 return rows,roots

def validate(packet):
 try:
  rows,roots=decode(packet);e=Evaluator()
  for j,r in enumerate(rows):
   tag,kind,f,p,q,g,*tail=r;args=tail[:tail[6]]
   if tag==CALL:e.template(kind,args,f)
   elif tag==MP:require(rows[p][2]==e.I(rows[q][2],f),'MP formula')
   elif tag==GEN:require(f==e.Q(g,rows[p][2]),'GEN formula')
   else:require(f==e.primitive(kind,args),'AX formula')
  return {'status':'valid','conclusions':[rows[k][2] for k in roots if k<len(rows)],'evaluations':e.evaluations,'max_numeral_bits':e.max_bits}
 except Invalid as ex:return {'status':'invalid','reason':str(ex)}
 except Limit as ex:return {'status':'limit','reason':str(ex)}

def call(kind,args,f=None):
 require(nat(kind) and kind<KIND_COUNT,'CALL kind range');require(len(args)==len(TEMPLATES[kind]['parameters']),'CALL arity')
 if f is None:f=Evaluator().template(kind,args)
 row=[CALL,kind,f,0,0,0,*args,*([0]*(6-len(args))),len(args),0,0,0];row_shape(row,0);return row

def upgrade95(packet):
 # The exact95 prefix has unchanged numeric template IDs, outputs and guards.
 rows,roots=decode(packet,min_width=4,kind_count=95)
 return encode(rows,width=max(MIN_WIDTH,packet['width']),roots=roots)
