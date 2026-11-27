from pathlib import Path
import json, math, functools, hashlib
HERE=Path(__file__).parent
ROOT=HERE.parent.parent
Z=('Z',); S=('S',); L=('L',); R=('R',)
def C(a,b): return ('C',a,b)
def P(a,b): return ('P',a,b)
def T(a,b): return ('It',a,b)
def E(a,b): return ('E',a,b)
def I(a,b): return ('Imp',a,b)
def v(i): return ('v',i)
Id=P(L,R); Base=P(Z,Id); Step=P(C(S,L),R)
def schemas(a,b,c):
 return [E(C(C(a,b),c),C(a,C(b,c))),E(C(a,Id),a),E(C(Z,a),Z),E(C(L,P(a,b)),a),E(C(R,P(a,b)),b),E(C(T(a,b),Base),a),E(C(T(a,b),Step),C(b,T(a,b))),I(E(c,a),I(E(c,b),E(a,b))),I(E(a,b),E(C(a,c),C(b,c))),I(E(a,b),E(C(c,a),C(c,b))),I(E(C(L,a),C(L,b)),I(E(C(R,a),C(R,b)),E(a,b))),I(E(C(a,Base),b),I(E(C(a,Step),C(c,a)),E(a,T(b,c)))) ]
SCHEMAS=schemas(v(0),v(1),v(2))
def pair(a,b): return (a+b)*(a+b+1)//2+b
def unpair(n):
 s=(math.isqrt(8*n+1)-1)//2;b=n-s*(s+1)//2;return s-b,b
ATOM={'Z':0,'S':1,'L':5,'R':9}
@functools.lru_cache(None)
def decode(n):
 if n==0:return Z
 if n%4==1:return {1:S,5:L,9:R}.get(n,Z)
 a,b=unpair(n//4);assert a<n and b<n
 return {0:C,2:T,3:P}[n%4](decode(a),decode(b))
def numeric(t,rho):
 k=t[0]
 if k=='v':return rho[t[1]]
 if k in ATOM:return ATOM[k]
 a,b=(numeric(x,rho) for x in t[1:]);return 4*pair(a,b)+{'C':0,'It':2,'P':3}[k]
def substitute(t,rho):
 if t[0]=='v':return rho[t[1]]
 if len(t)==1:return t
 return (t[0],)+(tuple(substitute(x,rho) for x in t[1:]))
def numeric_formula(f,rho):
 if f[0]=='E':return ('E',numeric(f[1],rho),numeric(f[2],rho))
 return ('Imp',numeric_formula(f[1],rho),numeric_formula(f[2],rho))
def encode_horn(f,version):
 if f[0]=='E':return (4*pair(f[1],f[2])+2) if version==4 else (2*pair(f[1],f[2])+1)
 return version*pair(encode_horn(f[1],version),encode_horn(f[2],version))
def spine(f):
 if f[0]=='E':return [],f
 assert f[0]=='Imp' and f[1][0]=='E';tail,end=spine(f[2]);return [f[1]]+tail,end
class Proof:
 def __init__(self):self.nodes=[];self.index={};self.rows=[];self.conclusions=[];self.axioms={};self.reflexives={};self.norms={}
 def node(self,t):
  if t in self.index:return self.index[t]
  if len(t)==1:n=[t[0]]
  else:n=[t[0],self.node(t[1]),self.node(t[2])]
  j=len(self.nodes);self.nodes.append(n);self.index[t]=j;return j
 def ax(self,i,args):
  args=tuple(args)+(Z,)*(3-len(args));key=(i,args)
  if key in self.axioms:return self.axioms[key]
  f=substitute(SCHEMAS[i],args);j=len(self.rows)
  self.rows.append({'kind':'AX','schema':i,'args':[self.node(x) for x in args],'conclusion':self.node(f)})
  self.conclusions.append(f);self.axioms[key]=j;return j
 def mp(self,major,minor):
  f=self.conclusions[major];assert f[0]=='Imp' and f[1]==self.conclusions[minor]
  j=len(self.rows);self.rows.append({'kind':'MP','major':major,'minor':minor,'conclusion':self.node(f[2])});self.conclusions.append(f[2]);return j
 def refl(self,a):
  if a in self.reflexives:return self.reflexives[a]
  r=self.ax(1,[a]);u=self.ax(7,[a,a,C(a,Id)]);q=self.mp(self.mp(u,r),r);self.reflexives[a]=q;return q
 def sym(self,q):
  _,a,b=self.conclusions[q];return self.mp(self.mp(self.ax(7,[b,a,a]),q),self.refl(a))
 def trans(self,p,q):
  _,a,b=self.conclusions[p];_,b1,c=self.conclusions[q];assert b==b1
  return self.mp(self.mp(self.ax(7,[a,c,b]),self.sym(p)),q)
 def compose_first(self,p,c):
  _,a,b=self.conclusions[p];return self.mp(self.ax(8,[a,b,c]),p)
 def compose_second(self,p,c):
  _,a,b=self.conclusions[p];return self.mp(self.ax(9,[a,b,c]),p)
 def cong(self,op,p,q):
  _,a,a1=self.conclusions[p];_,b,b1=self.conclusions[q]
  if op=='C':return self.trans(self.compose_first(p,b),self.compose_second(q,a1))
  if op=='P':
   u=P(a,b);u1=P(a1,b1)
   lp=self.trans(self.trans(self.ax(3,[a,b]),p),self.sym(self.ax(3,[a1,b1])))
   rp=self.trans(self.trans(self.ax(4,[a,b]),q),self.sym(self.ax(4,[a1,b1])))
   return self.mp(self.mp(self.ax(10,[u,u1]),lp),rp)
  assert op=='It';u=T(a,b)
  base=self.trans(self.ax(5,[a,b]),p)
  step=self.trans(self.ax(6,[a,b]),self.compose_first(q,u))
  return self.mp(self.mp(self.ax(11,[u,a1,b1]),base),step)
 def norm(self,t,rho):
  key=t,tuple(rho)
  if key in self.norms:return self.norms[key]
  if t[0]=='v':out=self.refl(decode(rho[t[1]]))
  elif len(t)==1:out=self.refl(t)
  else:
   a=numeric(t[1],rho);b=numeric(t[2],rho)
   out=self.cong(t[0],self.norm(t[1],rho),self.norm(t[2],rho))
   if t[0]=='C' and a==0 and b==0:out=self.trans(out,self.ax(2,[Z]))
  expected=E(substitute(t,tuple(map(decode,rho))),decode(numeric(t,rho)))
  assert self.conclusions[out]==expected,(t,rho,self.conclusions[out],expected)
  self.norms[key]=out;return out
 def ax_template(self,i,rho):
  fs=SCHEMAS[i];prem,end=spine(fs);cached={}
  def apply(inputs):
   assert len(inputs)==len(prem)
   key=tuple(inputs)
   if key in cached:return cached[key]
   out=self.ax(i,list(map(decode,rho)))
   for p,q in zip(prem,inputs):
    left=self.norm(p[1],rho);right=self.norm(p[2],rho)
    want=E(decode(numeric(p[1],rho)),decode(numeric(p[2],rho)))
    assert self.conclusions[q]==want
    transported=self.trans(self.trans(left,q),self.sym(right))
    out=self.mp(out,transported)
   out=self.trans(self.trans(self.sym(self.norm(end[1],rho)),out),self.norm(end[2],rho))
   cached[key]=out;return out
  return apply

def ax(i,args):return {'kind':'AX','schema':i,'args':list(args)+( [0]*(3-len(args)))}
def mp(major,minor):return {'kind':'MP','major':major,'minor':minor}
def raw_refl(n):
 ci=4*pair(n,numeric(Id,[]));return [ax(1,[n]),ax(7,[n,n,ci]),mp(1,0),mp(2,0)]
def append_rows(dst,src):
 off=len(dst)
 for row in src:
  r=dict(row)
  if r['kind']=='MP':r['major']+=off;r['minor']+=off
  dst.append(r)
 return len(dst)-1
examples=[]
for i in range(7):examples.append((f'axiom_{i}',[ax(i,[0 if i==2 else 13,17,0])]))
for i in [7,8,9]:
 rows=raw_refl(13);pidx=len(rows)-1
 rows.append(ax(i,[13,13,13 if i==7 else 17]));rows.append(mp(len(rows)-1,pidx))
 if i==7:rows.append(mp(len(rows)-1,pidx))
 examples.append((f'axiom_{i}_applied',rows))
rows=[];lp=append_rows(rows,raw_refl(4*pair(5,13)));rp=append_rows(rows,raw_refl(4*pair(9,13)))
rows.append(ax(10,[13,13]));rows.append(mp(len(rows)-1,lp));rows.append(mp(len(rows)-1,rp));examples.append(('axiom_10_two_holes',rows))
u=4*pair(13,17)+2
rows=[ax(5,[13,17]),ax(6,[13,17]),ax(11,[u,13,17]),mp(2,0),mp(3,1)];examples.append(('axiom_11_two_holes',rows))
Pout=Proof();out=[]
for name,rows in examples:
 forms=[];templates=[];closed=[];saved=[]
 for j,row in enumerate(rows):
  if row['kind']=='AX':
   f=numeric_formula(SCHEMAS[row['schema']],row['args']);fun=Pout.ax_template(row['schema'],row['args'])
  else:
   m=row['major'];s=row['minor'];assert m<j and s<j
   assert forms[m][0]=='Imp' and forms[m][1]==forms[s]
   assert not spine(forms[s])[0]
   f=forms[m][2];oldfun=templates[m];minorproof=closed[s]
   def fun(inputs,oldfun=oldfun,minorproof=minorproof):return oldfun([minorproof]+list(inputs))
  forms.append(f);templates.append(fun);closed.append(fun([]) if not spine(f)[0] else None)
  r=dict(row);r['current_hex']=hex(encode_horn(f,4));r['historical_hex']=hex(encode_horn(f,2));saved.append(r)
 last=forms[-1];assert last[0]=='E';expected=E(decode(last[1]),decode(last[2]));result=closed[-1];assert Pout.conclusions[result]==expected
 out.append({'name':name,'raw_rows':saved,'symbolic_result_row':result,'symbolic_result':Pout.node(expected)})
assert len(Pout.rows)<30000 and len(Pout.nodes)<20000
pins={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in ['lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean','lanes/pra-machine/calibration-audit.txt','lanes/emitter-sharing/pra-next/delete-right-id-calibration.txt','lanes/emitter-sharing/pra-next/pra243-calibration.txt']}
artifact={'format':'PRA-current-code-examples-v1','scope':'Finite examples of formula recoding and raw-term symbolic proof transport; not a kernel theorem or proof of a contradiction. Old atom assignment is used before the separately proved S/L swap.','pins':pins,'symbolic_nodes':Pout.nodes,'symbolic_rows':Pout.rows,'examples':out}
path=HERE/'current-code-examples.json';path.write_text(json.dumps(artifact,separators=(',',':'))+'\n')
print(json.dumps({'examples':len(out),'symbolic_rows':len(Pout.rows),'symbolic_nodes':len(Pout.nodes),'bytes':path.stat().st_size,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}))
