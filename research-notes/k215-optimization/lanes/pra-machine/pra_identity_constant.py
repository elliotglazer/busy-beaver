"""Exact twelve-Horn-rule check for a primitive identity constant J=13."""
from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent
T=lambda x:tuple(map(T,x))if isinstance(x,list)else x
old=[(name,T(f))for name,f in json.loads((H/'pra-iter12-axioms.json').read_text())]
C=lambda a,b:('C',a,b)
P=lambda a,b:('P',a,b)
E=lambda a,b:('E',a,b)
I=lambda a,b:('I',a,b)
J='13';ID=P('5','9')
def rewrite(f):
 if f==ID:return J
 return tuple(rewrite(t)for t in f)if isinstance(f,tuple)else f
new=[(n,rewrite(f))for n,f in old]
def subst(f,env):
 if isinstance(f,str):return env.get(f,f)
 return tuple(subst(t,env)for t in f)
class Proof:
 def __init__(self):self.rows=[];self.cache={}
 def add(self,f,r,*data):
  if f in self.cache:return self.cache[f]
  k=len(self.rows);self.rows.append((f,r,data));self.cache[f]=k;return k
 def ax(self,j,a='a',b='b',c='c'):return self.add(subst(new[j][1],dict(a=a,b=b,c=c)),'AX',j,a,b,c)
 def mp(self,p,q):
  a,b=self.rows[p][0],self.rows[q][0];assert b[0]=='I'and b[1]==a
  return self.add(b[2],'MP',p,q)
 def hyp(self,f):return self.add(f,'H')
 def euclid(self,x,y):
  a,b=self.rows[x][0],self.rows[y][0];assert a[0]==b[0]=='E'and a[1]==b[1]
  return self.mp(y,self.mp(x,self.ax(7,a[2],b[2],a[1])))
 def refl(self,t):
  r=self.ax(1,t);return self.euclid(r,r)
 def sym(self,p):return self.euclid(p,self.refl(self.rows[p][0][1]))
 def trans(self,p,q):return self.euclid(self.sym(p),q)
 def left(self,c,p):
  _,a,b=self.rows[p][0];return self.mp(p,self.ax(9,a,b,c))
 def right(self,p,c):
  _,a,b=self.rows[p][0];return self.mp(p,self.ax(8,a,b,c))
 def pair(self,p,q):
  _,a,b=self.rows[p][0];_,c,d=self.rows[q][0]
  x=self.trans(self.ax(3,a,c),self.trans(p,self.sym(self.ax(3,b,d))))
  y=self.trans(self.ax(4,a,c),self.trans(q,self.sym(self.ax(4,b,d))))
  return self.mp(y,self.mp(x,self.ax(10,P(a,c),P(b,d))))
 def assumptions(self,j):
  f,r,ds=self.rows[j]
  if r=='H':return {f}
  if r=='AX':return set()
  return self.assumptions(ds[0])|self.assumptions(ds[1])

def verify(rows,axioms,allowed):
 for k,(f,r,ds)in enumerate(rows):
  if r=='AX':
   j,a,b,c=ds;assert f==subst(axioms[j][1],dict(a=a,b=b,c=c))
  elif r=='MP':
   p,q=ds;assert 0<=p<k and 0<=q<k and rows[q][0]==I(rows[p][0],f)
  else:assert r=='H'and not ds and f in allowed
 return True

def main():
 p=Proof()
 # J and P(L,R) have equal left and right projections.
 lp=p.trans(p.ax(1,'5'),p.sym(p.ax(3,'5','9')))
 rp=p.trans(p.ax(1,'9'),p.sym(p.ax(4,'5','9')))
 ji=p.mp(rp,p.mp(lp,p.ax(10,J,ID)));assert p.rows[ji][0]==E(J,ID)
 # The old right-identity schema follows for arbitrary symbolic parameter a.
 rightid=p.trans(p.sym(p.left('a',ji)),p.ax(1,'a'))
 assert p.rows[rightid][0]==old[1][1]
 # The old and new recursion-base argument are equal.
 nb=P('0',J);ob=P('0',ID);bb=p.pair(p.refl('0'),ji)
 assert p.rows[bb][0]==E(nb,ob)
 it=('R','a','b')
 base=p.trans(p.sym(p.left(it,bb)),p.ax(5))
 assert p.rows[base][0]==old[5][1]
 # Actual premise-to-conclusion adapter for the old uniqueness rule.
 f=old[11][1];hp=p.hyp(f[1]);hq=p.hyp(f[2][1])
 newbase=p.trans(p.left('a',bb),hp)
 unique=p.mp(hq,p.mp(newbase,p.ax(11)))
 assert p.rows[unique][0]==f[2][2]
 verify(p.rows,new,{f[1],f[2][1]})
 for j in(ji,rightid,bb,base):assert not p.assumptions(j)
 assert p.assumptions(unique)=={f[1],f[2][1]}
 assert all(old[j]==new[j]for j in range(12)if j not in(1,5,11))
 wrong=list(new);wrong[1]=(wrong[1][0],subst(wrong[1][1],{'13':'17'}))
 rejected=False
 try:verify(p.rows,wrong,{f[1],f[2][1]})
 except AssertionError:rejected=True
 assert rejected
 report={'status':'PRIMITIVE_IDENTITY_SCHEMA_ADAPTER_PASS','proof_rows':len(p.rows),'new_axioms':12,'identity_constant':13,'derived_identity':p.rows[ji][0],'changed_original_rows':[1,5,11],'unchanged_original_rows':9,'axiom_refutation_no_new_assumptions':True,'changed_identity_schema_rejected':True,'endpoints':{'J_equals_old_identity':ji,'old_right_identity':rightid,'base_arguments_equal':bb,'old_iteration_base':base,'old_uniqueness_from_its_actual_two_premises':unique},'scope':'Finite AX/MP derivation and rule adapters from the modified twelve schemas. New J is interpreted as identity in the upper PRA interpretation; numeric/source/runtime checks are separate.'}
 raw=(json.dumps({'report':report,'new_schemas':new,'proof':p.rows},separators=(',',':'))+'\n').encode();assert len(raw)<250000
 (H/'pra-identity-constant-proof.json').write_bytes(raw)
 report['sha256']=hashlib.sha256(raw).hexdigest();report['bytes']=len(raw)
 (H/'pra-identity-constant-result.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report))
if __name__=='__main__':main()
