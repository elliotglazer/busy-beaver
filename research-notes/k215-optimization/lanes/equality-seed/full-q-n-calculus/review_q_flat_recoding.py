"""Independent small-string format check; no logical verifier or proof expansion."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,itertools
H=Path(__file__).resolve().parent
S=H.parents[2]/'lanes/logical-basis/bb195-metatheory/q-proof-flat-recoding.py'
assert hashlib.sha256(S.read_bytes()).hexdigest()=='3ff9e55e87e3d430ab02c849ccf326816918d5768cd51faa8fa8068609c942d9'
t=ast.parse(S.read_text(encoding='utf-8-sig'))
# Load only the producer's pure functions. Its main writes to the author's lane.
ctx={'CAP':4096}
exec(compile(ast.Module(body=[n for n in t.body if isinstance(n,ast.FunctionDef) and n.name!='main'],type_ignores=[]),str(S),'exec'),ctx)
def gamma(n):
 b=format(n,'b');return '0'*(len(b)-1)+b
def read_gamma(s,pos):
 first=s.find('1',pos)
 if first<0:raise ValueError()
 n=first-pos+1;end=first+n
 if end>len(s):raise ValueError()
 return int(s[first:end],2),end
def decode(s,fixed):
 if not s or s[0]!='1' or any(x not in '01' for x in s):raise ValueError()
 n,pos=read_gamma(s,1);n-=1
 if n>len(s)-pos:raise ValueError()
 if fixed:
  w,pos=read_gamma(s,pos)
  if w>len(s) or len(s)-pos!=n*w:raise ValueError()
  xs=[int(s[pos+k*w:pos+(k+1)*w],2) for k in range(n)]
  if w!=max([1]+[(x+1).bit_length() for x in xs]):raise ValueError()
 else:
  xs=[]
  for _ in range(n):
   x,pos=read_gamma(s,pos);xs.append(x-1)
  if pos!=len(s):raise ValueError()
 return xs
def outcome(f,*a):
 try:return ('OK',f(*a))
 except ValueError:return ('INVALID',)
counts=[0,0];total=0
for length in range(13):
 for bits in itertools.product('01',repeat=length):
  s=''.join(bits);total+=1
  for fixed,name in enumerate(('gamma','fixed')):
   a=outcome(decode,s,bool(fixed));b=outcome(ctx['decode_'+name],s)
   assert a==b,(s,name,a,b)
   if a[0]=='OK':
    counts[fixed]+=1;xs=a[1]
    assert ctx['encode_'+name](xs)==s
    g=ctx['encode_gamma'](xs);f=ctx['encode_fixed'](xs)
    assert decode(g,False)==decode(f,True)==xs
    assert len(f)<=4*(len(g)+2)**2 and len(g)<=6*len(f)+4
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SMALL_STRING_RECODING_PASS','all_binary_strings_max_length':12,'strings_checked':total,'canonical_gamma':counts[0],'canonical_fixed':counts[1],'source_sha256':hashlib.sha256(S.read_bytes()).hexdigest(),'scope':'Complete small binary-string comparison of codecs, round trips and two size inequalities. Not a Q verifier, kernel theorem or uniform arithmetic proof.'}
(H/'ordinary-q-flat-recoding-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result))
