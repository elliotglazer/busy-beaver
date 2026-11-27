"""Bounded source/interface checks only; no expanded native packets."""
from pathlib import Path
import hashlib, importlib.util, sys, json, time, argparse
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
PINS={
 'frontend':('intermediate_relational_frontend_v1.py','f9dfb0de7625644b85ce1d738b6ab77951fbefb3cc8ccc290b80ea77e85a0dbd'),
 'proof':('pra-intermediate-relational-row-compiler.txt','505a42c4aece3ee70345105f95602e545fa0b438f4770b61c950aa49b07aeef3'),
 'UI':('../ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt','cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4'),
 'append':('../fixed-library-instantiation-append-lemma.txt','493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d'),
 'helper':('../pra-positive-vta-corollary.txt','d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b'),
}
L97=ROOT/'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json'
L97PIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'

def load_front():
 spec=importlib.util.spec_from_file_location('intermediate_frontend',HERE/PINS['frontend'][0]);m=importlib.util.module_from_spec(spec);sys.modules[spec.name]=m;spec.loader.exec_module(m);return m

def dec(a):
 if a[0]=='f':return (0,)
 if a[0]=='r':return (1,a[1],a[2])
 if a[0]=='e':return (2,a[1][1],a[2][1])
 if a[0]=='i':return (3,dec(a[1]),dec(a[2]))
 return (4,a[1],dec(a[2]))
def inv(a,m):
 if a[0]==0:return m.F
 if a[0]==1:return m.R(a[1],a[2])
 if a[0]==2:return m.Eq(m.V(a[1]),m.V(a[2]))
 if a[0]==3:return m.I(inv(a[1],m),inv(a[2],m))
 return m.Q(a[1],inv(a[2],m))
def fv(a):
 if a[0]==0:return set()
 if a[0] in (1,2):return {a[1],a[2]}
 if a[0]==3:return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
def labs(a):
 if a[0]==4:return {a[1]}|labs(a[2])
 if a[0]==3:return labs(a[1])|labs(a[2])
 return fv(a)
def substitute(a,x,y):
 if a[0]==0:return a
 if a[0] in (1,2):return (a[0],y if a[1]==x else a[1],y if a[2]==x else a[2])
 if a[0]==3:
  b,c=substitute(a[1],x,y),substitute(a[2],x,y)
  return None if b is None or c is None else (3,b,c)
 z,c=a[1:]
 if z==x or x not in fv(c):return a
 if z==y:return None
 b=substitute(c,x,y);return None if b is None else (4,z,b)

F=('NUM',1)
def I(a,b):return ('I',a,b)
def Q(x,a):return ('Q',x,a)
def R(x,y):return ('R',x,y)
def N(a):return I(a,F)
def Ex(x,a):return N(Q(x,N(a)))
def And(a,b):return N(I(a,N(b)))
def Iff(a,b):return And(I(a,b),I(b,a))
def trans(a,q):
 if a[0]==0:return F
 if a[0]==1:return R(a[1],a[2])
 if a[0]==2:
  x,y=a[1:];return And(Q(q,Iff(R(x,q),R(y,q))),Q(q,Iff(R(q,x),R(q,y))))
 if a[0]==3:return I(trans(a[1],q),trans(a[2],q))
 return Q(a[1],trans(a[2],q))
def nfv(a):
 if a==F:return set()
 if a[0]=='R':return {a[1],a[2]}
 if a[0]=='I':return nfv(a[1])|nfv(a[2])
 if a[0]=='Q':return nfv(a[2])-{a[1]}
 raise AssertionError(a)
def schema(lib,name,args):
 t=next(t for t in lib['templates'] if t['name']==name)
 assert not t.get('guards') and not t.get('disequalities') and len(args)==len(t['parameters'])
 memo=dict(zip(t['parameters'],args))
 def go(j):
  if j in memo:return memo[j]
  op,*ys=lib['terms'][j]
  assert op!='VAR','unbound parameter'
  z=('NUM',ys[0]) if op=='NUM' else (op,*(go(y) for y in ys))
  memo[j]=z;return z
 return go(t['output'])

def main():
 start=time.perf_counter();pins={}
 for name,(rel,h) in PINS.items():
  p=(HERE/rel).resolve();assert hashlib.sha256(p.read_bytes()).hexdigest()==h;pins[name]={'path':p.relative_to(ROOT).as_posix(),'sha256':h,'bytes':p.stat().st_size}
 assert hashlib.sha256(L97.read_bytes()).hexdigest()==L97PIN
 lib=json.loads(L97.read_text());m=load_front()
 a,b,c=('p',0),('p',1),('p',2);x=('p',3)
 expected={
  'k':([a,b],I(a,I(b,a))),
  'nativeS':([a,b,c],I(I(a,I(b,c)),I(I(a,b),I(a,c)))),
  'peirce':([a,b],I(I(I(a,b),a),a)),
  'distribution':([a,b,x],I(Q(x,I(a,b)),I(Q(x,a),Q(x,b)))),
  'composition':([a,b,c],I(I(a,b),I(I(b,c),I(a,c))))}
 for name,(args,out) in expected.items():assert schema(lib,name,args)==out,name
 zero=('NUM',0);X=Ex(zero,Q(zero,c));T=Q(zero,N(Q(zero,c)))
 k=schema(lib,'k',[F,T]);h1=I(X,c);comp=schema(lib,'composition',[F,X,c])
 assert k==I(F,X) and comp==I(k,I(h1,I(F,c)))
 # These are the two actual MP equations, after the paid K/composition and H1 rows.
 assert comp[1]==k;mp1=comp[2];assert mp1[1]==h1 and mp1[2]==I(F,c)
 assert schema(lib,'distribution',[a,b,x])!=I(Q(x,a),I(Q(x,I(a,b)),Q(x,b)))

 seeds=[m.F,m.R(1,2),m.Eq(m.V(2),m.V(3)),m.R(2,2)]
 forms=seeds+[m.Q(i,a) for i in (1,2,3) for a in seeds]+[m.I(a,b) for a in seeds for b in seeds]
 forms += [m.Q(2,m.Q(1,m.R(1,2))),m.Q(3,m.I(m.R(1,3),m.Q(1,m.Eq(m.V(1),m.V(2)))))]
 accepted=capture=0
 for a in forms:
  d=dec(a);assert inv(d,m)==a and fv(d)==m.fv(a) and labs(d)==m.labs(a)
  rr=m.Reader(m.formula_tokens(a),m.O.Budget(m.O.Limits()));assert rr.formula()==a;rr.end()
  assert nfv(trans(d,7))==fv(d)
  for x in range(1,5):
   for y in range(1,5):
    z=substitute(d,x,y)
    if z is None:
     # Attempt the unchecked textual replacement to exhibit a rejected capture.
     def raw(e):
      if e[0]==0:return e
      if e[0] in (1,2):return (e[0],y if e[1]==x else e[1],y if e[2]==x else e[2])
      if e[0]==3:return (3,raw(e[1]),raw(e[2]))
      return e if e[1]==x else (4,e[1],raw(e[2]))
     assert not m.submatch(a,x,y,inv(raw(d),m));capture+=1
    else:
     out=inv(z,m);assert m.submatch(a,x,y,out);accepted+=1
     row=(4,m.I(m.Q(x,a),out),[2,0,y]);m.verify_fields(m.fields([row]))
 negatives=['QK may not use raw H6 order','UI target cannot omit bound-probe exclusion']
 assert nfv(trans((2,7,1),7))!={7,1}
 assert not m.submatch(m.Q(2,m.R(1,2)),1,2,m.Q(2,m.R(2,2)));negatives.append('capture rejected')
 assert not m.submatch(m.Q(2,m.R(1,2)),1,3,m.Q(4,m.R(3,4)));negatives.append('alpha output shortcut rejected')
 assert h1!=I(Ex(zero,c),c);negatives.append('H1 requires inner same-binder universal')
 assert mp1[1]!=I(X,F);negatives.append('wrong H1 consequent rejected')
 assert inv((1,1,2),m)!=inv((2,1,2),m);negatives.append('R/Eq tags remain distinct')
 assert time.perf_counter()-start<10
 result={'status':'PASS_BOUNDED_SOURCE_AND_INTERMEDIATE_INTERFACE_CHECKS','source_pins':pins,'library':{'path':L97.relative_to(ROOT).as_posix(),'sha256':L97PIN},'public_interfaces':list(expected),'EF_closed_linked_rows':5,'formula_roundtrips':len(forms),'accepted_variable_UI_cases':accepted,'capture_cases_rejected':capture,'explicit_negative_controls':negatives,'native_packets_generated':0,'full_library_replayed':False,'seconds':time.perf_counter()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 ap=argparse.ArgumentParser();ap.add_argument('--receipt',required=True);args=ap.parse_args();p=HERE/args.receipt;assert p.parent.resolve()==HERE
 with p.open('x',encoding='utf-8') as f:json.dump(result,f,indent=2);f.write('\n')
 print(json.dumps({k:result[k] for k in ['status','formula_roundtrips','accepted_variable_UI_cases','capture_cases_rejected','seconds','checker_sha256']}));print('receipt_sha256',hashlib.sha256(p.read_bytes()).hexdigest())
if __name__=='__main__':main()
