"""Small explicit K/S/Peirce audit of the guarded-positive-row adapter."""
from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent
I=lambda a,b:('I',a,b)
K=lambda a,b:I(a,I(b,a))
S=lambda a,b,c:I(I(a,I(b,c)),I(I(a,b),I(a,c)))
P=lambda a,b:I(I(I(a,b),a),a)
class Proof:
 def __init__(self):self.rows=[]
 def add(self,f,r,*ds):self.rows.append((f,r,ds));return len(self.rows)-1
 def hyp(self,f):return self.add(f,'H')
 def ax(self,r,*v):return self.add({'K':K,'S':S,'P':P}[r](*v),r,*v)
 def mp(self,a,b):
  assert self.rows[b][0][:1]==('I',) and self.rows[b][0][1]==self.rows[a][0]
  return self.add(self.rows[b][0][2],'MP',a,b)
 def identity(self,a):
  x=self.ax('K',a,I(a,a));y=self.ax('K',a,a);z=self.ax('S',a,I(a,a),a)
  return self.mp(y,self.mp(x,z))
 def weaken(self,j,a):return self.mp(j,self.ax('K',self.rows[j][0],a))
 def compose(self,a,b,c,ab,bc):
  abc=self.weaken(bc,a);z=self.ax('S',a,b,c)
  return self.mp(ab,self.mp(abc,z))
 def copy(self,p):
  ids=[]
  for f,r,ds in p.rows:
   if r=='MP':ids.append(self.mp(ids[ds[0]],ids[ds[1]]))
   else:ids.append(self.add(f,r,*ds))
  return ids
 def deduce(self,h):
  q=Proof();ids=[]
  for f,r,ds in self.rows:
   if f==h:j=q.identity(h)
   elif r=='MP':
    a,b=ds;g=self.rows[a][0];s=q.ax('S',h,g,f)
    j=q.mp(ids[a],q.mp(ids[b],s))
   else:
    x=q.add(f,r,*ds);j=q.weaken(x,h)
   ids.append(j)
  assert q.rows[-1][0]==I(h,self.rows[-1][0]);return q

def verify(p,allowed,endpoint):
 for i,(f,r,ds)in enumerate(p.rows):
  if r=='H':assert f in allowed and not ds
  elif r=='MP':
   a,b=ds;assert 0<=a<i and 0<=b<i and p.rows[b][0]==I(p.rows[a][0],f)
  else:assert f=={'K':K,'S':S,'P':P}[r](*ds)
 assert p.rows[-1][0]==endpoint
 return True

def main():
 A,B,F,T='A','B','F','T';NA=I(I(A,F),T);NB=I(I(B,F),T);bridge=I(F,T);hyp=I(T,F);R=I(A,I(B,F))
 # From old A and F->T prove (A->F)->T.
 old=Proof();a=old.hyp(A);b=old.hyp(bridge);x=old.hyp(I(A,F));old.mp(old.mp(a,x),b)
 forward=old.deduce(I(A,F));verify(forward,{A,bridge},NA)
 # From new N(A) prove F->T.
 p=Proof();n=p.hyp(NA);f=p.hyp(F);af=p.weaken(f,A);p.mp(af,n)
 bp=p.deduce(F);verify(bp,{NA},bridge)
 # An old refutation using TWO separate removed-row instances.
 q=Proof();ids=q.copy(bp);br=ids[-1];a=q.hyp(A);b=q.hyp(B);r=q.hyp(R);q.mp(q.mp(b,q.mp(a,r)),br)
 for removed,newrow in ((B,NB),(A,NA)):
  q=q.deduce(removed);at=len(q.rows)-1;h=q.hyp(hyp);af=q.compose(removed,T,F,at,h);n=q.hyp(newrow);q.mp(af,n)
 q=q.deduce(hyp);last=len(q.rows)-1;q.mp(last,q.ax('P',T,F));verify(q,{NA,NB,R},T)
 # This context is consistent if either removed row remains unavailable.
 imp=lambda a,b:not a or b
 assert imp(imp(False,False),False)==False
 wrong=Proof();wrong.rows=list(q.rows);f,r,ds=wrong.rows[-1];wrong.rows[-1]=(F,r,ds)
 rejected=False
 try:verify(wrong,{NA,NB,R},T)
 except AssertionError:rejected=True
 assert rejected
 report={'status':'CHECKED_K_S_PEIRCE_ADAPTER','forward_rows':len(forward.rows),'bridge_rows':len(bp.rows),'two_instance_reverse_rows':len(q.rows),'all_hypotheses':sorted(map(str,{NA,NB,R})),'no_old_A_or_B_hypothesis_survives':True,'changed_endpoint_rejected':True,'scope':'Explicit finite Hilbert derivations. K/S/Peirce availability in the PA-driver rho8 calculus is inherited from its existing classical propositional calibration; this is not a new machine runtime check.'}
 data={'report':report,'forward':forward.rows,'bridge':bp.rows,'two_instance_reverse':q.rows}
 raw=(json.dumps(data,separators=(',',':'))+'\n').encode();assert len(raw)<1000000
 (H/'pra257-guarded-zero-adapter.json').write_bytes(raw)
 report['certificate_sha256']=hashlib.sha256(raw).hexdigest();report['certificate_bytes']=len(raw)
 (H/'pra257-guarded-zero-adapter-result.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report))
if __name__=='__main__':main()
