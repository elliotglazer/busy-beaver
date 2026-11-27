"""Ten-family substitution-only replacement of the thirteen-family V/S design."""
from pathlib import Path
import json
from functools import lru_cache
from local_substitution import F,R,I,Q,S,O,fv
H=Path(__file__).resolve().parent

def check_rule(k,args,ps):
 if k=='SF':
  x,y=args;assert not ps;return S(x,y,F,F)
 if k=='SR0':
  x,y,a,b=args;assert x!=a and x!=b and not ps;return S(x,y,R(a,b),R(a,b))
 if k=='SR2':
  x,y=args;assert not ps;return S(x,y,R(x,x),R(y,y))
 if k=='SRL':
  x,y,b=args;assert b!=x and not ps;return S(x,y,R(x,b),R(y,b))
 if k=='SRR':
  x,y,a=args;assert a!=x and not ps;return S(x,y,R(a,x),R(a,y))
 if k=='SI':
  x,y,a,aa,b,bb=args;assert ps==[S(x,y,a,aa),S(x,y,b,bb)];return S(x,y,I(a,b),I(aa,bb))
 if k=='SQ':
  x,y,z,a,b=args;assert z!=x and z!=y and ps==[S(x,y,a,b)];return S(x,y,Q(z,a),Q(z,b))
 if k=='SB':
  x,y,z,a=args;assert ps==[S(x,z,a,a)];return S(x,y,Q(z,a),Q(z,a))
 if k=='US':
  x,y,a,b=args;assert ps==[S(x,y,a,b)];return O(I(Q(x,a),b))
 if k=='UV':
  x,y,a=args;assert x!=y and ps==[S(x,y,a,a)];return O(I(a,Q(x,a)))
 raise ValueError(k)

class Proof:
 def __init__(self):self.rows=[];self.values=[];self.cache={}
 def emit(self,k,args,refs=()):
  out=check_rule(k,args,[self.values[j]for j in refs]);key=(k,args,tuple(refs))
  if key in self.cache:return self.cache[key]
  i=len(self.rows);self.rows.append((k,args,tuple(refs)));self.values.append(out);self.cache[key]=i;return i
 @lru_cache(None)
 def sub(self,x,y,a):
  k=a[0]
  if k=='F':return F,self.emit('SF',(x,y))
  if k=='R':
   l,r=a[1:]
   if x not in (l,r):return a,self.emit('SR0',(x,y,l,r))
   if l==r==x:return R(y,y),self.emit('SR2',(x,y))
   if l==x:return R(y,r),self.emit('SRL',(x,y,r))
   return R(l,y),self.emit('SRR',(x,y,l))
  if k=='I':
   b,ib=self.sub(x,y,a[1]);c,ic=self.sub(x,y,a[2])
   return I(b,c),self.emit('SI',(x,y,a[1],b,a[2],c),(ib,ic))
  if k=='Q':
   z,body=a[1:]
   if z==x or z==y:
    if z!=x and x in fv(body):raise ValueError('capture')
    unchanged,i=self.sub(x,z,body);assert unchanged==body
    return a,self.emit('SB',(x,y,z,body),(i,))
   b,ib=self.sub(x,y,body);return Q(z,b),self.emit('SQ',(x,y,z,body,b),(ib,))
  raise ValueError(a)
 def vac(self,x,a):
  assert x not in fv(a)
  y=x+1;b,ib=self.sub(x,y,a);assert b==a
  return self.emit('UV',(x,y,a),(ib,))

def replay(rows):
 vals=[]
 for i,(k,args,refs)in enumerate(rows):
  assert all(0<=j<i for j in refs);vals.append(check_rule(k,args,[vals[j]for j in refs]))
 return vals

def main():
 p=Proof();a=I(Q(2,I(R(0,2),F)),R(1,0));b,si=p.sub(0,3,a)
 assert b==I(Q(2,I(R(3,2),F)),R(1,3))
 ui=p.emit('US',(0,3,a,b),(si,));vi=p.vac(4,a)
 # Binder equals source: SB consumes a real structural S(x,x,body,body) proof.
 bound=Q(0,I(R(0,2),Q(0,R(0,0))));bound_out,bound_i=p.sub(0,3,bound);assert bound_out==bound
 # Binder equals target, but source absent, is a valid identity substitution.
 vacbound=Q(3,I(R(1,3),Q(0,R(0,1))));same,same_i=p.sub(2,3,vacbound);assert same==vacbound
 # A nonvacuous x=y substitution is legal; it does NOT justify UV.
 identity,id_i=p.sub(0,0,a);assert identity==a
 assert replay(p.rows)==p.values
 bad=0
 for thunk in (lambda:Proof().sub(0,2,a),
               lambda:check_rule('UV',(0,0,a),[p.values[id_i]]),
               lambda:check_rule('US',(0,3,a,R(9,9)),[p.values[si]]),
               lambda:check_rule('SB',(0,3,2,R(0,2)),[S(0,0,R(0,2),R(0,2))]),
               lambda:check_rule('SR0',(0,3,0,1),[])):
  try:thunk()
  except(AssertionError,ValueError):bad+=1
 assert bad==5
 # No-op iff absence, for distinct source and target, on an explicit small corpus.
 corpus=[F]+[R(i,j)for i in range(3)for j in range(3)]
 corpus += [Q(k,t)for k in range(3)for t in tuple(corpus)]
 tests=captures=0
 for t in corpus:
  for x in range(3):
   for y in range(3):
    if x==y:continue
    q=Proof()
    try:b,i=q.sub(x,y,t)
    except ValueError:captures+=1;continue
    assert (b==t)==(x not in fv(t));assert replay(q.rows)==q.values;tests+=1
 out={'status':'TEN_RULE_SUBSTITUTION_ONLY_PASS','families':['SF','SR0','SR2','SRL','SRR','SI','SQ','SB','US','UV'],
      'total_rows':len(p.rows),'UI_endpoint':p.values[ui],'VAC_endpoint':p.values[vi],
      'negative_controls':bad,'no_op_iff_absence_cases':tests,'capture_rejections':captures,
      'scope':'Abstract exact named-variable syntax. Native F/R00 aliases and physical implementation remain separate.'}
 (H/'merged-substitution-example.json').write_text(json.dumps({'rows':p.rows,'result':out},indent=2)+'\n')
 print(json.dumps(out))
if __name__=='__main__':main()
