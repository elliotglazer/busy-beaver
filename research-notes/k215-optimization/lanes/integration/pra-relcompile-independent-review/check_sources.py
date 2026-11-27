from pathlib import Path
import argparse,hashlib,json,time
ROOT=Path(__file__).resolve().parents[3];HERE=Path(__file__).resolve().parent
D='lanes/integration/pra-proof-translation-technique-review/'
PINS={
 'note':(D+'relational-row-compiler/pra-intermediate-relational-row-compiler.txt','505a42c4aece3ee70345105f95602e545fa0b438f4770b61c950aa49b07aeef3'),
 'frontend':(D+'relational-row-compiler/intermediate_relational_frontend_v1.py','f9dfb0de7625644b85ce1d738b6ab77951fbefb3cc8ccc290b80ea77e85a0dbd'),
 'producer_checker':(D+'relational-row-compiler/check_relcompile_sources_v1.py','fa62ff4597ef48a6b159ceb8ce5b927453035e62f8d68b3c7dd0d59ef6abac5a'),
 'UI':(D+'ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt','cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4'),
 'append':(D+'fixed-library-instantiation-append-lemma.txt','493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d'),
 'helper':(D+'pra-positive-vta-corollary.txt','d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b'),
 'original':('lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'),
 'G':('lanes/logical-basis/bb195-metatheory/ordinary-q-proof-code-alignment.txt','d347c335ddf7415b463d695f9684639f3c6cb8ebf32e462f61287fed97aef788'),
 'leaves':('lanes/k-schema/viable-alternative/source-equality-neighborhood-axiom-recipes.txt','cffb1b6ef3a2b747d228c792fcf1a99369274e11b798c6e1eff892bdbf7f32d9'),
 'base97':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
F=('F',)
def I(a,b):return ('I',a,b)
def Q(x,a):return ('Q',x,a)
def N(a):return I(a,F)
def Ex(x,a):return N(Q(x,N(a)))
def R(x,y):return ('R',x,y)
def Eq(x,y):return ('Eq',x,y)
def fields_formula(a):
 tag=a[0]
 if tag=='F':return [0]
 if tag=='Eq':return [1,0,a[1],0,a[2]]
 if tag=='R':return [4,a[1],a[2]]
 if tag=='I':return [2]+fields_formula(a[1])+fields_formula(a[2])
 assert tag=='Q';return [3,a[1]]+fields_formula(a[2])
def parse_formula(xs,positive=True,allow_r=True):
 assert all(type(v) is int and v>=0 for v in xs)
 def get(i):assert i<len(xs);return xs[i]
 def label(i):v=get(i);assert v>0 or not positive;return v
 def go(i):
  tag=get(i);i+=1
  if tag==0:return F,i
  if tag==1:
   assert get(i)==get(i+2)==0
   return Eq(label(i+1),label(i+3)),i+4
  if tag==4:
   assert allow_r;return R(label(i),label(i+1)),i+2
  if tag==2:
   a,j=go(i);b,k=go(j);return I(a,b),k
  assert tag==3;v=label(i);a,j=go(i+1);return Q(v,a),j
 a,i=go(0);assert i==len(xs);return a

def fv(a):
 if a==F:return set()
 if a[0] in ('Eq','R'):return set(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
def labs(a):
 if a[0]=='Q':return {a[1]}|labs(a[2])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 return fv(a)
def match(a,x,y,b):
 if a[0]!=b[0]:return False
 if a==F:return b==F
 if a[0] in ('Eq','R'):return b==(a[0],*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return match(a[1],x,y,b[1]) and match(a[2],x,y,b[2])
 z,c=a[1:]
 if b[1]!=z:return False
 if z==x:return a==b
 if z==y and x in fv(c):return False
 return match(c,x,y,b[2])
def sub_partial(a,x,y):
 if x not in fv(a):return a
 if a[0] in ('Eq','R'):return (a[0],*(y if z==x else z for z in a[1:]))
 if a[0]=='I':
  b,c=sub_partial(a[1],x,y),sub_partial(a[2],x,y)
  return None if b is None or c is None else I(b,c)
 z,c=a[1:]
 if z==x:return a
 if z==y:return None
 b=sub_partial(c,x,y);return None if b is None else Q(z,b)

def internal(a):
 if a==F:return (0,)
 if a[0]=='R':return (1,a[1],a[2])
 if a[0]=='Eq':return (2,a[1],a[2])
 if a[0]=='I':return (3,internal(a[1]),internal(a[2]))
 return (4,a[1],internal(a[2]))
def inverse(t):
 if t[0]==0:assert len(t)==1;return F
 if t[0] in (1,2):assert len(t)==3;return (('R' if t[0]==1 else 'Eq'),t[1],t[2])
 if t[0]==3:return I(inverse(t[1]),inverse(t[2]))
 assert t[0]==4;return Q(t[1],inverse(t[2]))
def lift(a):
 if a==F:return F
 if a[0]=='Eq':return Eq(a[1]+1,a[2]+1)
 if a[0]=='I':return I(lift(a[1]),lift(a[2]))
 assert a[0]=='Q';return Q(a[1]+1,lift(a[2]))

def schema_match(p,a,e=None):
 if e is None:e={}
 if isinstance(p,str):
  if p not in e:e[p]=a
  return e[p]==a
 return len(p)==len(a) and p[0]==a[0] and all(schema_match(x,y,e) for x,y in zip(p[1:],a[1:]))
SCHEMAS=[I('a',I('b','a')),I(I('a',I('b','c')),I(I('a','b'),I('a','c'))),I(I(I('a','b'),'a'),'a'),I(F,'a')]
def valid_rule(rule,a,ann,prior,leaves=()):
 if rule in range(4):return not ann and schema_match(SCHEMAS[rule],a)
 if rule==4:return len(ann)==3 and ann[:2]==[2,0] and ann[2]>0 and a[0]=='I' and a[1][0]=='Q' and match(a[1][2],a[1][1],ann[2],a[2])
 if rule==5:
  if ann or a[0]!='I' or a[1][0]!='Q' or a[1][2][0]!='I':return False
  x=a[1][1];b,c=a[1][2][1:];return a[2]==I(Q(x,b),Q(x,c))
 if rule==6:return not ann and a[0]=='I' and a[2][0]=='Q' and a[1]==a[2][2] and a[2][1] not in fv(a[1])
 if rule==9:return len(ann)==2 and all(0<=j<len(prior) for j in ann) and prior[ann[0]]==I(prior[ann[1]],a)
 if rule==10:return len(ann)==2 and 0<=ann[0]<len(prior) and a==Q(ann[1],prior[ann[0]])
 if rule==11:return len(ann)==1 and 0<=ann[0]<len(leaves) and a==leaves[ann[0]]
 return False

def record(row):
 rule,a,ann=row;f=fields_formula(a);body=[rule,len(f)]+f+[len(ann)]+ann;return [len(body)]+body
def stream(rows):return [len(rows)]+sum((record(r) for r in rows),[])
def check_stream(xs,leaves=()):
 assert all(type(v) is int and v>=0 for v in xs) and xs and 0<xs[0]<=len(xs)-1
 pos=1;prior=[];rs=[]
 for _ in range(xs[0]):
  assert pos<len(xs);length=xs[pos];pos+=1;assert length<=len(xs)-pos
  row=xs[pos:pos+length];pos+=length;assert len(row)>=3
  rule,fl=row[:2];assert fl<=len(row)-3;a=parse_formula(row[2:2+fl]);tail=row[2+fl:];assert tail and tail[0]==len(tail)-1;ann=tail[1:]
  assert valid_rule(rule,a,ann,prior,leaves);prior.append(a);rs.append((rule,a,ann))
 assert pos==len(xs);return rs

def gamma(k):
 assert k>=1;s=bin(k)[2:];return '0'*(len(s)-1)+s
def G(xs):return int('1'+gamma(len(xs)+1)+''.join(gamma(x+1) for x in xs),2)
def unG(p):
 assert type(p) is int and p>0;s=bin(p)[3:];i=0
 def item():
  nonlocal i
  z=0
  while i<len(s) and s[i]=='0':z+=1;i+=1
  assert i+z<len(s);r=int(s[i:i+z+1],2);i+=z+1;return r
 n=item()-1;assert n<=len(s)-i;xs=[item()-1 for _ in range(n)];assert i==len(s);return xs

def native(lib,name,args):
 t=next(s for s in lib['templates'] if s['name']==name);assert not t['guards'] and not t.get('disequalities',[]) and len(args)==len(t['parameters']);memo=dict(zip(t['parameters'],args))
 def go(k):
  if k not in memo:
   row=lib['terms'][k];assert row[0]!='VAR'
   if row[0]=='NUM':memo[k]=F if row[1]==1 else ('NUM',row[1])
   else:assert all(0<=v<k for v in row[1:]);memo[k]=(row[0],*(go(v) for v in row[1:]))
  return memo[k]
 return go(t['output'])

def main():
 start=time.monotonic();inputs={};data={}
 for key,(name,pin) in PINS.items():
  raw=(ROOT/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin and len(raw)<3*1024*1024;inputs[key]={'path':name,'sha256':pin,'bytes':len(raw)}
  if key=='base97':data[key]=json.loads(raw);assert len(data[key]['terms'])<50000
 hand=ROOT/(D+'relational-row-compiler/handoff.json');inputs['handoff']={'path':str(hand.relative_to(ROOT)),'sha256':hashlib.sha256(hand.read_bytes()).hexdigest(),'bytes':hand.stat().st_size}
 lib=data['base97'];a,b,c,x=[('P',i) for i in range(4)]
 required={'k':([a,b],I(a,I(b,a))),'nativeS':([a,b,c],I(I(a,I(b,c)),I(I(a,b),I(a,c)))),'peirce':([a,b],I(I(I(a,b),a),a)),'distribution':([a,b,x],I(Q(x,I(a,b)),I(Q(x,a),Q(x,b)))),'composition':([a,b,c],I(I(a,b),I(I(b,c),I(a,c))))}
 for name,(args,out) in required.items():assert native(lib,name,args)==out
 zero=('NUM',0);T=Q(zero,N(Q(zero,a)));X=Ex(zero,Q(zero,a));k=native(lib,'k',[F,T]);h1=I(X,a);comp=native(lib,'composition',[F,X,a]);assert X==I(T,F) and k==I(F,X) and comp==I(k,I(h1,I(F,a)))
 assert h1!=I(Ex(zero,a),a)
 assert native(lib,'distribution',[a,b,x])!=I(Q(x,a),I(Q(x,I(a,b)),Q(x,b)))
 forms=[F,R(1,2),Eq(2,3),Q(2,R(1,2)),Q(2,Q(2,Eq(1,2))),I(Q(2,R(1,2)),Eq(1,3)),Q(1,Q(2,R(1,2)))]
 syntax=0
 for a in forms:
  assert parse_formula(fields_formula(a))==inverse(internal(a))==a
  for x in range(1,4):
   for y in range(1,4):
    b=sub_partial(a,x,y)
    if b is not None:
     assert match(a,x,y,b);check_stream(stream([(4,I(Q(x,a),b),[2,0,y])]))
    syntax+=1
 positives=[];negative=[]
 def good(name,rows,leaves=()):
  xs=stream(rows);assert unG(G(xs))==xs;check_stream(xs,leaves);positives.append(name)
 def bad(name,fn):
  try:fn()
  except (AssertionError,IndexError,ValueError,TypeError):negative.append(name)
  else:raise AssertionError('accepted corruption '+name)
 a,b=R(1,2),R(2,3)
 for rule,c,ann in [(0,I(a,I(b,a)),[]),(1,I(I(a,I(b,a)),I(I(a,b),I(a,a))),[]),(2,I(I(I(a,b),a),a),[]),(3,I(F,a),[]),(4,I(Q(1,a),R(3,2)),[2,0,3]),(5,I(Q(1,I(a,b)),I(Q(1,a),Q(1,b))),[]),(6,I(a,Q(3,a)),[])]:good('logical '+str(rule),[(rule,c,ann)])
 good('leaf followed by GEN',[(11,a,[0]),(10,Q(1,a),[0,1])],[a])
 guard=Eq(1,1);M=I(guard,I(a,b));N0=I(guard,a);out=I(guard,b);S=I(M,I(N0,out))
 good('conditional guarded functional MP',[(11,M,[0]),(11,N0,[1]),(1,S,[]),(9,I(N0,out),[2,0]),(9,out,[3,1])],[M,N0])
 for label,row,ls in [('theory7',(7,Q(1,Eq(1,1)),[0]),()),('theory8',(8,a,[0]),()),('forwardMP',(9,a,[0,0]),()),('forwardGEN',(10,Q(1,a),[0,1]),()),('missingLeaf',(11,a,[0]),()),('forgedLeaf',(11,b,[0]),(a,)),('capturingUI',(4,I(Q(1,Q(2,a)),Q(2,R(2,2))),[2,0,2]),()),('alphaUI',(4,I(Q(1,Q(2,a)),Q(4,R(3,4))),[2,0,3]),()),('freeVacuity',(6,I(a,Q(1,a)),[]),()),('functionalUI',(4,I(Q(1,a),b),[1,1]),()),('extraAnnotation',(0,I(a,I(b,a)),[0]),())]:bad(label,lambda row=row,ls=ls:check_stream(stream([row]),ls))
 bad('zeroOperand',lambda:parse_formula([4,0,2]));bad('zeroBinder',lambda:parse_formula([3,0,0]));bad('unknownFormulaTag',lambda:parse_formula([5]));bad('formulaTrailing',lambda:parse_formula([0,0]));bad('streamTrailing',lambda:check_stream(stream([(3,I(F,a),[])])+[0]));bad('GTrailing',lambda:unG((G([1,2])<<1)|1));bad('GTruncated',lambda:unG(G([1,2])>>1))
 original=[Eq(0,1),Q(0,Eq(0,1)),Q(1,Eq(0,1)),Q(1,Q(1,Eq(0,2))),I(Eq(0,0),Q(2,Eq(1,2)))]
 lift_count=0
 for a in original:
  assert parse_formula(fields_formula(a),False,False)==a
  z=lift(a);assert parse_formula(fields_formula(z))==z and fv(z)=={v+1 for v in fv(a)} and labs(z)=={v+1 for v in labs(a)}
  for x in range(3):
   for y in range(3):
    b=sub_partial(a,x,y)
    if b is not None:assert match(a,x,y,b) and match(z,x+1,y+1,lift(b))
    lift_count+=1
 result={'status':'INDEPENDENT_BOUNDED_SOURCE_CHECK_PASS','inputs':inputs,'native_interfaces':list(required),'EF_exact_composition_equations':True,'source_roundtrip_forms':len(forms),'UI_source_cases':syntax,'original_fragment_lift_cases':lift_count,'positive_streams':positives,'corruption_controls':negative,'scope':'No producer imports, producer execution, generated native packet, new native endpoint, or full base replay. Universal claim audited separately by source induction.','seconds':time.monotonic()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 assert result['seconds']<25
 ap=argparse.ArgumentParser();ap.add_argument('--receipt');args=ap.parse_args()
 if args.receipt:
  p=HERE/args.receipt;assert p.parent.resolve()==HERE
  with p.open('x',encoding='utf-8') as f:json.dump(result,f,indent=2);f.write('\n')
 print(json.dumps({k:result[k] for k in ['status','seconds','UI_source_cases','original_fragment_lift_cases','corruption_controls']}))
if __name__=='__main__':main()
