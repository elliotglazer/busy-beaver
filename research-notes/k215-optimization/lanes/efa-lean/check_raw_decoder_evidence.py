"""Independent bounded AX/MP checker. Does not import the proof producer."""
from pathlib import Path
import json,hashlib,copy,datetime
D=Path(__file__).resolve().parent;R=D.parents[1]
CONSTS={'Z':0,'S':1,'L':5,'R':9,'ADD':13,'SUB':17,'EXP':21,'J':25}
Z,S,L,RR,A,U,X,J=[(k,) for k in CONSTS]
C=lambda x,y:('C',x,y);P=lambda x,y:('P',x,y);SUM=lambda x,y:('SUM',x,y)
E=lambda x,y:('E',x,y);I=lambda x,y:('Imp',x,y)
B=P(Z,J);T=P(C(S,L),RR);arg=lambda f:P(L,P(f,RR))
def schema(i,a,b,c):
 table={0:lambda:E(C(C(a,b),c),C(a,C(b,c))),1:lambda:E(C(a,J),a),2:lambda:E(C(Z,a),Z),3:lambda:E(C(L,P(a,b)),a),4:lambda:E(C(RR,P(a,b)),b),6:lambda:E(C(SUM(a,b),B),a),7:lambda:E(C(SUM(a,b),T),C(A,P(SUM(a,b),b))),15:lambda:I(E(c,a),I(E(c,b),E(a,b))),16:lambda:I(E(a,b),E(C(a,c),C(b,c))),17:lambda:I(E(a,b),E(C(c,a),C(c,b))),18:lambda:I(E(C(L,a),C(L,b)),I(E(C(RR,a),C(RR,b)),E(a,b))),19:lambda:I(E(C(a,B),C(b,B)),I(E(C(a,T),C(c,arg(a))),I(E(C(c,arg(b)),C(b,T)),E(a,b))))}
 assert i in table
 return table[i]()
def pairing(a,b):return ((a+b)*(a+b+1))//2+b
def inverse(n):
 lo,hi=0,n+1
 while lo+1<hi:
  m=(lo+hi)//2
  if m*(m+1)//2<=n:lo=m
  else:hi=m
 b=n-lo*(lo+1)//2;a=lo-b
 assert a>=0 and b>=0 and pairing(a,b)==n
 return a,b
def decode(n):
 assert isinstance(n,int) and n>=0
 if n==0:return Z
 if n%4==1:return next(((k,) for k,v in CONSTS.items() if v==n),Z)
 a,b=inverse(n//4);assert a<n and b<n
 return {0:C,2:SUM,3:P}[n%4](decode(a),decode(b))
def subst(e,rho):
 if isinstance(e,str):return (e,) if e in CONSTS else decode(rho[e])
 op,a,b=e;return (op,subst(a,rho),subst(b,rho))
def number(e,rho):
 if isinstance(e,str):return CONSTS[e] if e in CONSTS else rho[e]
 op,a,b=e;return 4*pairing(number(a,rho),number(b,rho))+{'C':0,'SUM':2,'P':3}[op]
def check(data):
 assert data['constants']==CONSTS
 assert data['meaning_sha256']=='7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe'
 for ci,cert in enumerate(data['certificates']):
  nodes=[]
  for raw in cert['nodes']:
   if len(raw)==1:assert raw[0] in CONSTS;t=(raw[0],)
   elif raw[0]=='V':assert len(raw)==2 and isinstance(raw[1],str);t=('V',raw[1])
   else:
    assert len(raw)==3 and raw[0] in {'C','SUM','P','E','Imp'}
    assert all(isinstance(x,int) and 0<=x<len(nodes) for x in raw[1:]);t=(raw[0],nodes[raw[1]],nodes[raw[2]])
   nodes.append(t)
  proofs=[];holes=[]
  for j,row in enumerate(cert['rows']):
   if row[0]=='AX':
    assert len(row)==5;_,i,a,b,c=row;f=schema(i,nodes[a],nodes[b],nodes[c])
   elif row[0]=='HYP':
    assert ci==0 and len(row)==3;f=E(nodes[row[1]],nodes[row[2]]);holes.append(f)
   elif row[0]=='MP':
    assert len(row)==3 and all(isinstance(k,int) and 0<=k<j for k in row[1:]);m,q=proofs[row[1]],proofs[row[2]]
    assert m[0]=='Imp' and m[1]==q;f=m[2]
   else:raise AssertionError('unknown proof row')
   assert f==nodes[cert['values'][j]];proofs.append(f)
  assert holes==[nodes[h] for h in cert['hypotheses']]
  last=proofs[cert['last']]
  if ci==0:
   a,ap,b,bp=[('V',s) for s in ['a','ap','b','bp']]
   assert holes==[E(a,ap),E(b,bp)] and last==E(SUM(a,b),SUM(ap,bp))
  else:
   assert holes==[]
   e,rho=cert['expression'],cert['environment'];n=number(e,rho)
   assert n==cert['numeric_value']
   assert last==E(subst(e,rho),decode(n))
   assert nodes[cert['substituted_term']]==subst(e,rho)
   assert nodes[cert['decoded_term']]==decode(n)
 return True

def main():
 data=json.loads((D/'raw-decoder-evidence.json').read_text());check(data)
 negative=[]
 def reject(name,mut):
  d=copy.deepcopy(data);mut(d)
  try:check(d)
  except (AssertionError,KeyError,IndexError):negative.append(name);return
  raise AssertionError('negative control passed: '+name)
 reject('wrong_J25_code',lambda d:d['constants'].__setitem__('J',29))
 reject('forbidden_deleted_eta',lambda d:next(r for r in d['certificates'][0]['rows'] if r[0]=='AX').__setitem__(1,5))
 reject('forward_MP_reference',lambda d:next(r for r in d['certificates'][0]['rows'] if r[0]=='MP').__setitem__(1,100000))
 reject('unrecorded_proof_hole',lambda d:d['certificates'][0]['hypotheses'].pop())
 reject('changed_normalized_number',lambda d:d['certificates'][1].__setitem__('numeric_value',1))
 reject('wrong_normalized_endpoint',lambda d:d['certificates'][1].__setitem__('last',0))
 meaning=R/'lanes/champion-lean-build/project/Champion/EFA303/Meaning.lean'
 assert hashlib.sha256(meaning.read_bytes()).hexdigest()==data['meaning_sha256']
 result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_SOURCE_EVIDENCE_NOT_LEAN','certificates':len(data['certificates']),'rows':sum(len(c['rows']) for c in data['certificates']),'negative_controls':negative,'proof_holes':[len(c['hypotheses']) for c in data['certificates']],'schema_numbers':sorted({r[1] for c in data['certificates'] for r in c['rows'] if r[0]=='AX'}),'evidence_sha256':hashlib.sha256((D/'raw-decoder-evidence.json').read_bytes()).hexdigest(),'meaning_sha256':data['meaning_sha256']}
 (D/'raw-decoder-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':main()
