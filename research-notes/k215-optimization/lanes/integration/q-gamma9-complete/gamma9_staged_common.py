from gamma9_common import setup as base_setup,HERE,W,E,K,M
import hashlib,json
def setup(start):
 assert hashlib.sha256((HERE/'gamma9_common.py').read_bytes()).hexdigest()=='a855fbbaa6fc51e10e4577d8fcb69dee6e35e764d264a26daac638b257312da8'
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
 # These old Gamma8 roots can be reused only because their complete
 # concrete endpoint formulas coincide, not because of similar role names.
 for name,pin,A,B in [
  ('out_forward','69bc35d069faad70e0098c4ceba01a26bba50e83f3505a20e8bae52cd88e9b60',AO0,AO1),
  ('out_reverse','a5eaadc75df3f36f75bc033fe843ff788a8c96884a040b4b953e4f96e9294d14',AO1,AO0),
  ('source_forward','fe463734bbabdd3095e13d7d14908d5e8584b622496b4c82c4eb5a0cf8d2f6c8',AS0,AS1),
  ('source_reverse','de9d55042acbde0f00352866084cdf7a2d3d34814cef3671f08d6bb88489155e',AS1,AS0)]:
  p=W/('lanes/integration/q-gamma8-complete/native-gamma8-'+name+'-certificate.json')
  raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000 and g['parse'](c,c['templates'][-1]['output'])==I(A,B)
 names=['Fa','fd34','fd35','fe34','fe35','B0','B1','AO0','AO1','AS0','AS1','RH0','RH1','NB0','NB1','EX0','EX1']
 vals=locals().copy();g.update({n:vals[n]for n in names});g['definition_names']+=names
 return g
