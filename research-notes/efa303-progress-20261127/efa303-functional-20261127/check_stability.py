"""Independently parse the literal bit proof; do not import either printer."""
import json,copy,hashlib
from pathlib import Path
D=Path(__file__).parent
BOT=('falsum',)
def I(a,b):return ('imp',a,b)
def A(i,a):return ('all',i,a)
def N(a):return I(a,BOT)
def stable(a):return I(N(N(a)),a)
def vt(t):
 if t[0]=='zero':return set()
 if t[0]=='var':return {t[1]}
 return set().union(*(vt(x) for x in t[1:]))
def vf(f):
 if f[0]=='falsum':return set()
 if f[0] in ('eq','lt'):return vt(f[1])|vt(f[2])
 if f[0]=='imp':return vf(f[1])|vf(f[2])
 return vf(f[2])-{f[1]}
def ts(t,i,u):
 if t[0]=='var':return u if t[1]==i else t
 if t[0]=='zero':return t
 return (t[0],*(ts(x,i,u) for x in t[1:]))
def fs(f,i,u):
 if f[0]=='falsum':return f
 if f[0] in ('eq','lt'):return (f[0],ts(f[1],i,u),ts(f[2],i,u))
 if f[0]=='imp':return I(fs(f[1],i,u),fs(f[2],i,u))
 j,b=f[1:]
 if j==i or i not in vf(b):return f
 if j in vt(u):raise ValueError('capture')
 return A(j,fs(b,i,u))
class Reader:
 def __init__(self,bits):
  if not bits or bits[0]!='1' or set(bits)-{'0','1'}:raise ValueError('word framing')
  self.bits=bits;self.at=1
 def n(self):
  p=self.at
  while p<len(self.bits) and self.bits[p]=='1':p+=1
  k=p-self.at
  if not k or p+k>=len(self.bits):raise ValueError('gamma truncation')
  w=self.bits[p+1:p+k+1]
  if w[0]!='1':raise ValueError('nonminimal gamma')
  self.at=p+k+1
  return int(w,2)-1
 def term(self):
  k=self.n()
  if k==0:return ('zero',)
  if k==1:return ('var',self.n())
  if k==2:return ('succ',self.term())
  if k in (3,4,5):return ({3:'add',4:'mul',5:'pow'}[k],self.term(),self.term())
  raise ValueError('term tag')
 def form(self):
  k=self.n()
  if k==0:return BOT
  if k in (1,2):return ({1:'eq',2:'lt'}[k],self.term(),self.term())
  if k==3:return I(self.form(),self.form())
  if k==4:return A(self.n(),self.form())
  raise ValueError('form tag')
 def proof(self):
  rows=[]
  for _ in range(self.n()):
   tag=self.n();f=self.form()
   if tag in (2,3,4):args=tuple(self.form() for _ in range({2:2,3:3,4:1}[tag]))
   elif tag==5:args=(self.n(),self.form(),self.form(),self.term())
   elif tag==6:args=(self.n(),self.form(),self.form())
   elif tag in (9,10):args=(self.n(),self.n())
   else:raise ValueError('non-permitted rule')
   rows.append((f,tag,args))
  if self.at!=len(self.bits):raise ValueError('trailing bits')
  return rows

def verify(rows):
 for at,(f,tag,args) in enumerate(rows):
  if tag==2:
   a,b=args;result=I(a,I(b,a))
  elif tag==3:
   a,b,c=args;result=I(I(a,I(b,c)),I(I(a,b),I(a,c)))
  elif tag==4:
   (a,)=args
   if a[0] not in ('eq','lt'):raise ValueError('non-atomic DNE')
   result=stable(a)
  elif tag==5:
   i,a,b,t=args
   if fs(a,i,t)!=b:raise ValueError('substitution mismatch')
   result=I(A(i,a),b)
  elif tag==6:
   i,a,b=args
   if i in vf(a):raise ValueError('export side condition')
   result=I(A(i,I(a,b)),I(a,A(i,b)))
  elif tag==9:
   j,k=args
   if min(j,k)<0 or max(j,k)>=at:raise ValueError('prior refs')
   ff=rows[k][0]
   if ff[0]!='imp' or ff[1]!=rows[j][0]:raise ValueError('MP')
   result=ff[2]
  elif tag==10:
   i,j=args
   if not 0<=j<at:raise ValueError('GEN prior ref')
   result=A(i,rows[j][0])
  else:raise ValueError('rule tag')
  if result!=f:raise ValueError('wrong output formula')
 return True

def reject(f):
 try:f()
 except (ValueError,IndexError):return True
 raise AssertionError('corruption accepted')

if __name__=='__main__':
 bits=(D/'stability-sample.bits').read_text().strip()
 rows=Reader(bits).proof();verify(rows)
 supplied=json.loads((D/'stability-sample.json').read_text())
 def tup(x):return tuple(map(tup,x)) if isinstance(x,list) else x
 assert rows[-1][0]==stable(tup(supplied['formula']))
 assert len(rows)==len(supplied['rows'])
 # Compare every parsed conclusion and literal constructor argument.
 names={2:'k',3:'s',4:'dne',5:'instantiate',6:'exportImp',9:'mp',10:'generalize'}
 assert all((f,names[t],a)==tup(s) for (f,t,a),s in zip(rows,supplied['rows']))
 controls=[]
 for label,alter in [
  ('non-atomic DNE',lambda rr:rr.__setitem__(0,(stable(BOT),4,(BOT,)))),
  ('wrong last conclusion',lambda rr:rr.__setitem__(-1,(BOT,rr[-1][1],rr[-1][2]))),
  ('forward MP reference',lambda rr:rr.__setitem__(next(i for i,r in enumerate(rr) if r[1]==9),(BOT,9,(len(rr),0)))),
 ]:
  bad=rows.copy();alter(bad);reject(lambda:verify(bad));controls.append(label)
 reject(lambda:Reader(bits[:-1]).proof());controls.append('truncated gamma')
 reject(lambda:Reader(bits+'0').proof());controls.append('trailing bit')
 # A structurally correct export axiom with its eigenvariable free must fail.
 a=('eq',('var',0),('zero',));bad=[(I(A(0,I(a,a)),I(a,A(0,a))),6,(0,a,a))]
 reject(lambda:verify(bad));controls.append('invalid export freshness')
 # Capturing replacement below all 1 is not an instantiation.
 b=A(1,('eq',('var',0),('var',1)));u=('var',1)
 bad=[(I(A(0,b),b),5,(0,b,b,u))]
 reject(lambda:verify(bad));controls.append('capturing instantiation')
 result={'status':'PASS','rows':len(rows),'code_bits':len(bits),'sha256':hashlib.sha256(bits.encode()).hexdigest(),'atomic_DNE_rows':sum(t==4 for _,t,_ in rows),'negative_controls':controls,'scope':'literal exact EFA1 logical fragment; no raw OC claim'}
 (D/'stability-independent.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n')
 print(json.dumps(result,indent=2))
