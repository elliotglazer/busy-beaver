from gamma10_common import setup as base_setup,HERE,W,E,K,M
import hashlib
def setup(start):
 assert hashlib.sha256((HERE/'gamma10_common.py').read_bytes()).hexdigest()=='1ba55246f563bd2489377fbfcdbda518a5c688c36837511fa08122e76d0e2ff8'
 g=base_setup(start);sub=g['subst'];im=g['impa'];an=g['anda'];al=g['alla']
 I=g['astI'];D=g['astD'];F=('F',)
 def pairalpha(A,x,y,z,w):
  assert A[:2]==('Q',x)
  d,b=im(sub(A[2],x,z));assert b[:2]==('Q',y)
  return ('Q',z,I(d,('Q',w,sub(b[2],y,w))))
 Fa=pairalpha(g['F0'],39,40,34,35)
 fd34,b=al(Fa,34);fd35,B0=al(b,35)
 fe34,b=al(g['F1'],34);fe35,B1=al(b,35)
 assert [fd34,fd35,fe34,fe35]==[D(*v)for v in [(34,40),(35,41),(34,35),(35,36)]]
 left,right=an(B0);AO0,RH0=im(left);assert im(right)==(RH0,AO0)
 AS0,tmp=an(RH0);NB0,EX0=an(tmp)
 left,right=an(B1);AO1,RH1=im(left);assert im(right)==(RH1,AO1)
 AS1,tmp=an(RH1);NB1,EX1=an(tmp)
 assert NB0==NB1
 assert im(EX0)[0][:2]==('Q',41)and im(EX1)[0][:2]==('Q',36)
 assert sub(AO0,32,26)==AS0 and sub(AO1,32,26)==AS1
 assert g['fv'](EX0)==g['fv'](EX1)=={1,28,30,34}
 names=['Fa','fd34','fd35','fe34','fe35','B0','B1','AO0','AO1','AS0','AS1','RH0','RH1','NB0','NB1','EX0','EX1']
 vals=locals().copy();g.update({n:vals[n]for n in names});g['definition_names']+=names
 return g
