from pathlib import Path
import json,hashlib,random
import raw_equation_printer as R
rng=random.Random(303)
class Build:
 def __init__(self):self.rows=[(0,0,()),(1,2,()),(3,7324,())]
 def ax(self,i,a=0,b=0,c=0):
  self.rows.append((2,R.head(i,a,b,c),(i,a,b,c)));return len(self.rows)-1
 def fire(self,i,a,b,c,refs):
  at=self.ax(i,a,b,c)
  for n,ref in enumerate(refs,1):
   self.rows.append((4,R.head(i,a,b,c,n),(ref,at)));at=len(self.rows)-1
  return at
 def refl(self,t):
  q=self.ax(2,t);return self.fire(14,t,t,R.C(t,25),(q,q))
 def sym(self,ref,a,b):
  assert self.rows[ref][1]==R.E(a,b)
  aa=self.refl(a)
  return self.fire(14,b,a,a,(ref,aa))
def check(rows):
 packet=R.extract_rows(rows,False)
 assert len(packet['nodes'])<=len(rows)
 assert R.decode(R.encode(rows))==rows
 again=R.extract(R.encode(rows),False)
 assert again==packet
 if packet['root'] is not None:
  R.verify_equations(packet['nodes'],packet['root'],False)
  q=R.encode_equations(packet['nodes'],packet['root'],False)
  assert R.decode_equations(q,False)==(packet['nodes'],packet['root'])
  assert q.bit_length()<=100*(R.encode(rows).bit_length()+2)**2
  back=R.reinsert(packet['nodes'],packet['root'],False)
  again=R.extract_rows(back,False)
  assert back[-1][1]==rows[-1][1]
  assert len(back)<=4*len(packet['nodes'])
  R.verify_equations(again['nodes'],again['root'],False)
 try:R.extract_rows(rows)
 except ValueError:pass
 else:raise AssertionError('nonrefutation accepted as refutation')
 return packet
checks=0;max_rows=0;total_eq=0
for i in range(19):
 for case in range(8):
  a,b,c=(rng.randrange(32) for _ in range(3))
  assert R.rule(i,a,b,c)==R.ast_rule(i,a,b,c)
  x=Build();x.ax(i,a,b,c);p=check(x.rows)
  checks+=1;total_eq+=len(p['nodes'])
for t in (0,1,2,4,25,7324):
 x=Build();e=x.refl(t);p=check(x.rows);checks+=1;total_eq+=len(p['nodes'])
 for i in(15,16):
  x.fire(i,t,t,13,(e,));p=check(x.rows);checks+=1;total_eq+=len(p['nodes'])
 l=x.refl(R.C(5,t));r=x.refl(R.C(9,t))
 x.fire(17,t,t,0,(l,r));p=check(x.rows);checks+=1;total_eq+=len(p['nodes']);max_rows=max(max_rows,len(x.rows))
# The three-premise induction rule is genuinely fired from legal raw equations.
x=Build()
left=R.C(0,R.P(R.C(1,5),9));right=R.C(0,R.P(5,R.P(0,9)))
l0=x.ax(3,R.P(R.C(1,5),9));r0=x.ax(3,R.P(5,R.P(0,9)))
ol=x.sym(l0,left,0);orr=x.sym(r0,right,0)
lr=x.fire(14,left,right,0,(ol,orr));rl=x.sym(lr,left,right)
base=x.refl(R.C(0,R.P(0,25)))
x.fire(18,0,0,0,(base,lr,rl))
p=check(x.rows);checks+=1;total_eq+=len(p['nodes']);max_rows=max(max_rows,len(x.rows))
# Repeated zero MP uses the real pair(0,0)=0 implication alias.
z=[(0,0,())]
for _ in range(1000):z.append((4,0,(len(z)-1,0)))
assert R.extract_rows(z,False)['final_class']=='zero';checks+=1
# Forged bridge, future references, altered exact axiom heads and equation parents.
bad=[
 [(0,0,()),(3,7324,()),(4,1,(0,1))],
 [(0,0,()),(4,0,(1,0))],
 [(2,R.head(3,0,0,0)+1,(3,0,0,0))],
 [(2,3,(19,0,0,0))],
 [(1,2,(0,))],
 [(0,0,()),(1,2,()),(4,0,(1,0))]
]
negative=0
for rows in bad:
 try:R.extract_rows(rows,False)
 except ValueError:negative+=1
 else:raise AssertionError('malformed raw accepted')
nodes=list(p['nodes'])
for k in range(len(nodes)):
 mut=list(nodes);i,a,b,c,refs,l,r=mut[k];mut[k]=(i,a,b,c,refs,l,r+1)
 try:R.verify_equations(mut,require_target=False)
 except ValueError:negative+=1
 else:raise AssertionError('altered equation accepted')
try:R.verify_equations([(3,0,0,0,(),0,4)])
except ValueError:negative+=1
else:raise AssertionError('forged0=4 accepted')
codec=0
for n in range(4096):
 rows=[(2,n,(n,0,1,2))]
 assert R.decode(R.encode(rows))==rows
 codec+=1
small_rejects=0
for n in range(1,1000):
 try:rows=R.decode(n)
 except ValueError:small_rejects+=1;continue
 assert R.encode(rows)==n
out={'status':'PASS','positive_prefix_cases':checks,'equation_nodes_checked_across_cases':total_eq,'largest_fixture_rows':max_rows,
'negative_cases':negative,'arbitrary_field_word_roundtrips':codec,'small_integer_rejections':small_rejects,'all19schemas_checked':True,'all5nonzeroHorn_arities_fired':True,
'zero_alias_MP_chain':1000,'scope':'Exact raw C to Equation-DAG extraction and reinsertion; not ordinary EFA proof generation; no accepting refutation fixture assumed',
'printer_sha256':hashlib.sha256(Path(R.__file__).read_bytes()).hexdigest()}
Path(__file__).with_name('raw-equation-checks.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(out))
