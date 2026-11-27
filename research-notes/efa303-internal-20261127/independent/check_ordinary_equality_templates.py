from pathlib import Path
import json,hashlib
import ordinary_equality_templates as T

# Independently parse the complete integer token word and constructor arguments.
def decode_proof(p):
 bits=bin(p)[3:];pos=0;fields=[]
 while pos<len(bits):
  begin=pos
  while pos<len(bits) and bits[pos]=='1':pos+=1
  k=pos-begin
  if not k or pos>=len(bits):raise ValueError('gamma')
  pos+=1
  if pos+k>len(bits) or bits[pos]!='1':raise ValueError('gamma payload')
  fields.append(int(bits[pos:pos+k],2)-1);pos+=k
 j=0
 def read():
  nonlocal j
  if j>=len(fields):raise ValueError('short fields')
  x=fields[j];j+=1;return x
 def term():
  tag=read()
  if tag==0:return ('zero',)
  if tag==1:return ('var',read())
  if tag==2:return ('succ',term())
  if tag in(3,4,5):return ({3:'add',4:'mul',5:'pow'}[tag],term(),term())
  raise ValueError('term tag')
 def formula():
  tag=read()
  if tag==0:return ('falsum',)
  if tag in(1,2):return ({1:'eq',2:'lt'}[tag],term(),term())
  if tag==3:return ('imp',formula(),formula())
  if tag==4:return ('all',read(),formula())
  raise ValueError('formula tag')
 n=read()
 if n>len(fields)-j:raise ValueError('count')
 rows=[]
 for _ in range(n):
  tag=read();f=formula()
  if tag==2:r='k';args=(formula(),formula())
  elif tag==3:r='s';args=(formula(),formula(),formula())
  elif tag==7:r='reflexive';args=(term(),)
  elif tag==8:r='leibniz';args=(read(),formula(),formula(),formula(),term(),term())
  elif tag==9:r='mp';args=(read(),read())
  else:raise ValueError('outside saved primitive subset')
  rows.append((f,r,args))
 if j!=len(fields):raise ValueError('trailing fields')
 return rows

bank={};proofs=0;rows_checked=0;negative=0;maxbits=0
cases=[
 (T.V(0),T.V(1),T.V(2),T.V(3)),
 (T.Z,T.S(T.Z),T.Op('add',T.V(5),T.Z),T.Op('pow',T.S(T.S(T.Z)),T.V(6))),
 (T.V(2**70),T.Op('mul',T.V(0),T.V(2**70)),T.S(T.V(17)),T.V(2**70+1))
]
for case,(a,b,c,d) in enumerate(cases):
 entries=[
 ('symmetry',T.symmetry(a,b),T.I(T.Eq(a,b),T.Eq(b,a))),
 ('transitivity',T.transitivity(a,b,c),T.I(T.Eq(a,b),T.I(T.Eq(b,c),T.Eq(a,c)))),
 ('successor_congruence',T.successor_congruence(a,b),T.I(T.Eq(a,b),T.Eq(T.S(a),T.S(b))))
 ]
 for op in('add','mul','pow'):
  entries.append((op+'_congruence',T.binary_congruence(op,a,b,c,d),T.I(T.Eq(a,b),T.I(T.Eq(c,d),T.Eq(T.Op(op,a,c),T.Op(op,b,d))))))
 for name,proof,expected in entries:
  T.check(proof.rows,expected);encoded=T.code(proof.rows);decoded=decode_proof(encoded)
  assert decoded==proof.rows
  T.check(decoded,expected);proofs+=1;rows_checked+=len(proof.rows);maxbits=max(maxbits,encoded.bit_length())
  if case==0:bank[name]={'endpoint':expected,'rows':proof.rows,'ordinary_code_hex':hex(encoded)}
  for index in range(len(proof.rows)):
   f,r,args=proof.rows[index]
   bad=proof.rows.copy();bad[index]=(T.I(('falsum',),f),r,args)
   try:T.check(bad,expected)
   except ValueError:negative+=1
   else:raise AssertionError('altered output accepted')
# Exact ordinary substitution capture guard, plus stopping at a shadowing binder.
a=('all',1,T.Eq(T.V(0),T.V(1)));l=('all',1,T.Eq(T.Z,T.V(1)));r=('all',1,T.Eq(T.V(1),T.V(1)))
bad=[(T.I(T.Eq(T.Z,T.V(1)),T.I(l,r)),'leibniz',(0,a,l,r,T.Z,T.V(1)))]
try:T.check(bad)
except ValueError:negative+=1
else:raise AssertionError('capture accepted')
q=T.Proof();q.leib(0,('all',0,T.Eq(T.V(0),T.V(1))),T.V(1),T.V(2));T.check(q.rows)
root=Path(__file__).resolve().parent
(root/'ordinary-equality-template-bank.json').write_text(json.dumps({'format':'actual EFA1 equality template instances','scope':'logical equality fragment only; no arithmetic/SUM/definition elimination','templates':bank},indent=2)+'\n',encoding='utf-8',newline='\n')
out={'status':'PASS','template_families':6,'checked_instantiations':proofs,'primitive_rows_checked':rows_checked,'negative_controls':negative,
'largest_ordinary_code_bits':maxbits,'integer_code_roundtrips':proofs,'shadowing_guard_check':True,
'printer_sha256':hashlib.sha256(Path(T.__file__).read_bytes()).hexdigest(),
'scope':'Exact frozen ordinary EFA1 primitive logical rows; not a complete raw-to-EFA printer'}
(root/'ordinary-equality-template-checks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(out))
