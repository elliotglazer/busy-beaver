"""Exact ten-line EFA1 witness family, not an EFA303 refutation compiler."""
from pathlib import Path
import json, hashlib, sys
sys.setrecursionlimit(20000)
P=Path(__file__).resolve().parent
MEANING=P/'inputs/Meaning.lean'
assert hashlib.sha256(MEANING.read_bytes()).hexdigest()=='7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe'
z=('zero',); ff=('falsum',)
def v(i):return ('var',i)
def su(t):return ('succ',t)
def pw(a,b):return ('pow',a,b)
def eq(a,b):return ('eq',a,b)
def imp(a,b):return ('imp',a,b)
def al(i,a):return ('all',i,a)
def neg(a):return imp(a,ff)
def ex(i,a):return neg(al(i,neg(a)))
def tv(t):
 if t[0]=='zero':return set()
 if t[0]=='var':return {t[1]}
 if t[0]=='succ':return tv(t[1])
 return tv(t[1])|tv(t[2])
def fv(a):
 if a[0]=='falsum':return set()
 if a[0] in ('eq','lt'):return tv(a[1])|tv(a[2])
 if a[0]=='imp':return fv(a[1])|fv(a[2])
 assert a[0]=='all';return fv(a[2])-{a[1]}
def st(t,i,u):
 if t[0]=='zero':return t
 if t[0]=='var':return u if t[1]==i else t
 if t[0]=='succ':return su(st(t[1],i,u))
 return (t[0],st(t[1],i,u),st(t[2],i,u))
def sf(a,i,u):
 if a[0]=='falsum':return a
 if a[0] in ('eq','lt'):return (a[0],st(a[1],i,u),st(a[2],i,u))
 if a[0]=='imp':
  l=sf(a[1],i,u);r=sf(a[2],i,u)
  return None if l is None or r is None else imp(l,r)
 assert a[0]=='all'
 j,b=a[1:]
 if j==i or i not in fv(b):return a
 if j in tv(u):return None
 b=sf(b,i,u)
 return None if b is None else al(j,b)
def expected(tag,args,previous):
 if tag==2:
  a,b=args;return imp(a,imp(b,a))
 if tag==3:
  a,b,c=args;return imp(imp(a,imp(b,c)),imp(imp(a,b),imp(a,c)))
 if tag==5:
  i,a,result,t=args
  assert sf(a,i,t)==result
  return imp(al(i,a),result)
 if tag==7:
  t,=args;return eq(t,t)
 if tag==9:
  j,k=args;assert 0<=j<len(previous) and 0<=k<len(previous)
  q=previous[k];assert q[0]=='imp' and q[1]==previous[j]
  return q[2]
 if tag==10:
  i,j=args;assert 0<=j<len(previous)
  return al(i,previous[j])
 raise AssertionError('constructor outside fixed family')
def check(lines):
 previous=[]
 for tag,args,result in lines:
  assert expected(tag,args,previous)==result
  previous.append(result)
 return previous[-1]
def family(r):
 t=v(0)
 for _ in range(r):t=pw(su(su(z)),t)
 B=eq(t,t);body=neg(eq(v(1),t));A=al(1,body)
 lines=[]
 def add(tag,*args):
  out=expected(tag,args,[x[2] for x in lines]);lines.append((tag,args,out));return len(lines)-1
 a=add(7,t)
 b=add(2,B,A)
 c=add(9,a,b)
 d=add(5,1,body,neg(B),t)
 e=add(3,A,B,ff)
 f=add(9,d,e)
 g=add(9,c,f)
 h=add(10,0,g)
 result=sf(lines[g][2],0,z);assert result is not None
 k=add(5,0,lines[g][2],result,z)
 add(9,h,k)
 assert len(lines)==10 and check(lines)==ex(1,eq(v(1),st(t,0,z)))
 return lines
# Concrete flat syntax coding from the frozen PREDICATES note.
def gamma(n):
 b=bin(n+1)[2:];return '1'*len(b)+'0'+b
def et(t):
 tags={'zero':0,'var':1,'succ':2,'add':3,'mul':4,'pow':5};a=gamma(tags[t[0]])
 if t[0]=='zero':return a
 if t[0]=='var':return a+gamma(t[1])
 if t[0]=='succ':return a+et(t[1])
 return a+et(t[1])+et(t[2])
def ef(a):
 tags={'falsum':0,'eq':1,'lt':2,'imp':3,'all':4};b=gamma(tags[a[0]])
 if a[0]=='falsum':return b
 if a[0] in ('eq','lt'):return b+et(a[1])+et(a[2])
 if a[0]=='imp':return b+ef(a[1])+ef(a[2])
 return b+gamma(a[1])+ef(a[2])
def encode(lines):
 out=[gamma(len(lines))]
 for tag,args,result in lines:
  out.extend([gamma(tag),ef(result)])
  if tag in [2,3]:out.extend(ef(a) for a in args)
  elif tag==5:
   i,a,result,t=args;out.extend([gamma(i),ef(a),ef(result),et(t)])
  elif tag==7:out.append(et(args[0]))
  elif tag in [9,10]:out.extend(gamma(n) for n in args)
 return ''.join(out)
def decode(bits):
 pos=0
 def number():
  nonlocal pos
  start=pos
  while pos<len(bits) and bits[pos]=='1':pos+=1
  ell=pos-start;assert ell>0 and pos<len(bits) and bits[pos]=='0';pos+=1
  b=bits[pos:pos+ell];assert len(b)==ell and b[0]=='1' and set(b)<={'0','1'};pos+=ell
  return int(b,2)-1
 def term():
  k=number();assert k<=5
  if k==0:return z
  if k==1:return v(number())
  if k==2:return su(term())
  return (['add','mul','pow'][k-3],term(),term())
 def formula():
  k=number();assert k<=4
  if k==0:return ff
  if k in [1,2]:return (['eq','lt'][k-1],term(),term())
  if k==3:return imp(formula(),formula())
  i=number();return al(i,formula())
 m=number();assert m>0;lines=[]
 for _ in range(m):
  k=number();result=formula()
  if k==2:args=(formula(),formula())
  elif k==3:args=(formula(),formula(),formula())
  elif k==5:args=(number(),formula(),formula(),term())
  elif k==7:args=(term(),)
  elif k in [9,10]:args=(number(),number())
  else:raise AssertionError('constructor outside checked family')
  lines.append((k,args,result))
 assert pos==len(bits)
 check(lines);return lines

def reject(lines):
 try:check(lines)
 except AssertionError:return True
 return False
cases=[]
for r in list(range(65))+[128,256,512]:
 lines=family(r);bits=encode(lines);assert decode(bits)==lines
 cases.append({'tower_depth':r,'ordinary_lines':len(lines),'proof_code_bitlength':len(bits)+1,'conclusion_formula_bits':len(ef(lines[-1][2]))})
 if r in [0,1,7,64,512]:
  bad=list(lines);tag,args,out=bad[2];bad[2]=(tag,(1,0),out);assert reject(bad)
  bad=list(lines);tag,args,out=bad[3];bad[3]=(tag,(args[0],args[1],ff,args[3]),out);assert reject(bad)
  bad=list(lines);tag,args,out=bad[7];bad[7]=(tag,args,al(1,lines[6][2]));assert reject(bad)
assert all(x['proof_code_bitlength']==cases[0]['proof_code_bitlength']+r['tower_depth']*(cases[1]['proof_code_bitlength']-cases[0]['proof_code_bitlength']) for x,r in zip(cases,cases))
# Keep a moderate complete written proof as a bitstring artifact, not merely counts.
(P/'depth7.efa-proof.bits').write_text(encode(family(7))+'\n',encoding='ascii',newline='\n')
for bad in [encode(family(7))[:-1],encode(family(7))+'0','0'+encode(family(7))[1:]]:
 try:decode(bad)
 except (AssertionError,IndexError):pass
 else:raise AssertionError('malformed payload accepted')
out={'status':'exact ordinary EFA1 proof family checked; no raw-transport claim','meaning_sha256':hashlib.sha256(MEANING.read_bytes()).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'families':cases,'proof_length_formula':str(cases[0]['proof_code_bitlength'])+' + '+str(cases[1]['proof_code_bitlength']-cases[0]['proof_code_bitlength'])+'*r bits','mutation_rejections':18,'depth7_bitstring_sha256':hashlib.sha256((P/'depth7.efa-proof.bits').read_bytes()).hexdigest(),'values_at_zero_depth0_through5':[0,1,2,4,16,65536],'depth6_value_bitlength':65537,'scope':'Only the finite syntactic proof family is checked. The standard growth argument in ATTEMPTS.md is conventional mathematics. No variable-depth term evaluator is used.'}
(P/'witness-family.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps({k:v for k,v in out.items() if k!='families'}));print('cases',len(cases),'max',cases[-1])
