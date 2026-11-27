"""Standalone checker. Does not import or execute the example producer."""
from pathlib import Path
import json,hashlib,copy
HERE=Path(__file__).parent;ROOT=HERE.parent.parent
TERM={'Z','S','L','R','C','P','It'}
def need(b,msg):
 if not b:raise ValueError(msg)
def c(a,b):return ('C',a,b)
def p(a,b):return ('P',a,b)
def it(a,b):return ('It',a,b)
def eq(a,b):return ('E',a,b)
def imp(a,b):return ('Imp',a,b)
z=('Z',);s=('S',);l=('L',);r=('R',)
def schema(i,a,b,d):
 identity=p(l,r);base=p(z,identity);step=p(c(s,l),r)
 cases=(
  eq(c(c(a,b),d),c(a,c(b,d))),
  eq(c(a,identity),a),
  eq(c(z,a),z),
  eq(c(l,p(a,b)),a),
  eq(c(r,p(a,b)),b),
  eq(c(it(a,b),base),a),
  eq(c(it(a,b),step),c(b,it(a,b))),
  imp(eq(d,a),imp(eq(d,b),eq(a,b))),
  imp(eq(a,b),eq(c(a,d),c(b,d))),
  imp(eq(a,b),eq(c(d,a),c(d,b))),
  imp(eq(c(l,a),c(l,b)),imp(eq(c(r,a),c(r,b)),eq(a,b))),
  imp(eq(c(a,base),b),imp(eq(c(a,step),c(d,a)),eq(a,it(b,d)))) )
 need(type(i) is int and 0<=i<12,'unknown schema');return cases[i]
def pair(a,b):return (a+b)*(a+b+1)//2+b
def split(n):
 need(type(n) is int and n>=0,'non-natural')
 lo,hi=0,n+1
 while lo+1<hi:
  mid=(lo+hi)//2
  if mid*(mid+1)//2<=n:lo=mid
  else:hi=mid
 y=n-lo*(lo+1)//2;x=lo-y;need(x>=0 and pair(x,y)==n,'pair inverse');return x,y
def term_value(t):
 if len(t)==1:return {'Z':0,'S':1,'L':5,'R':9}[t[0]]
 if t[0]=='RAW':return t[1]
 return 4*pair(term_value(t[1]),term_value(t[2]))+{'C':0,'P':3,'It':2}[t[0]]
def formula_value(t,version):
 if t[0]=='E':return (4*pair(term_value(t[1]),term_value(t[2]))+2) if version==4 else (2*pair(term_value(t[1]),term_value(t[2]))+1)
 need(t[0]=='Imp','formula constructor')
 return version*pair(formula_value(t[1],version),formula_value(t[2],version))
def parse_horn(n,version):
 need(n>0,'zero is outside positive Horn grammar')
 if (version==4 and n%4==2) or (version==2 and n%2==1):
  a,b=split(n//version);return ('E',a,b)
 need(n%version==0,'malformed formula tag')
 a,b=split(n//version);need(a<n and b<n,'nondecreasing formula recursion')
 aa=parse_horn(a,version);bb=parse_horn(b,version);need(aa[0]=='E','non-atomic Horn premise');return ('Imp',aa,bb)
def decode_term(n,memo=None):
 if memo is None:memo={}
 if n in memo:return memo[n]
 need(type(n) is int and n>=0,'term non-natural')
 if n==0:q=z
 elif n%4==1:q={1:s,5:l,9:r}.get(n,z)
 else:
  a,b=split(n//4);need(a<n and b<n,'nondecreasing term recursion');q=({0:'C',2:'It',3:'P'}[n%4],decode_term(a,memo),decode_term(b,memo))
 memo[n]=q;return q

def verify(data,check_pins=True):
 need(data['format']=='PRA-current-code-examples-v1','format')
 if check_pins:
  for path,digest in data['pins'].items():need(hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==digest,'changed source pin')
 terms=[];sorts=[]
 for j,n in enumerate(data['symbolic_nodes']):
  need(type(n) is list and len(n) in (1,3),'node arity')
  if len(n)==1:need(n[0] in {'Z','S','L','R'},'term atom');t=(n[0],);sort='term'
  else:
   tag,a,b=n;need(type(a) is int and type(b) is int and 0<=a<j and 0<=b<j,'node acyclicity')
   if tag in {'C','P','It'}:need(sorts[a]==sorts[b]=='term','term children');sort='term'
   elif tag=='E':need(sorts[a]==sorts[b]=='term','equality children');sort='formula'
   elif tag=='Imp':need(sorts[a]==sorts[b]=='formula','implication children');sort='formula'
   else:raise ValueError('unknown node tag')
   t=(tag,terms[a],terms[b])
  terms.append(t);sorts.append(sort)
 proof=[]
 for j,row in enumerate(data['symbolic_rows']):
  goal=row['conclusion'];need(type(goal) is int and 0<=goal<len(terms) and sorts[goal]=='formula','proof conclusion')
  if row['kind']=='AX':
   args=row['args'];need(len(args)==3 and all(type(x) is int and 0<=x<len(terms) and sorts[x]=='term' for x in args),'AX arguments')
   expected=schema(row['schema'],*(terms[x] for x in args))
  elif row['kind']=='MP':
   major,minor=row['major'],row['minor'];need(type(major) is int and type(minor) is int and 0<=major<j and 0<=minor<j,'proof forward reference')
   f=proof[major];need(f[0]=='Imp' and f[1]==proof[minor],'symbolic MP');expected=f[2]
  else:raise ValueError('non-AX/MP proof rule')
  need(expected==terms[goal],'wrong symbolic conclusion');proof.append(expected)
 schemas_seen=set();zero_alias_seen=False;malformed_term_seen=False
 for example in data['examples']:
  rows=[[],[]]
  for j,row in enumerate(example['raw_rows']):
   now=int(row['current_hex'],16);old=int(row['historical_hex'],16)
   hn=parse_horn(now,4);ho=parse_horn(old,2);need(hn==ho,'formula translation changes raw operands')
   if row['kind']=='AX':
    args=row['args'];need(len(args)==3 and all(type(x) is int and x>=0 for x in args),'numeric AX parameters')
    f=schema(row['schema'],*(('RAW',x) for x in args));schemas_seen.add(row['schema']);malformed_term_seen |= any(x%4==1 and x not in (1,5,9) for x in args)
    need(now==formula_value(f,4) and old==formula_value(f,2),'numeric axiom mismatch')
   elif row['kind']=='MP':
    m,a=row['major'],row['minor'];need(type(m) is int and type(a) is int and 0<=m<j and 0<=a<j,'numeric forward reference')
    need(rows[0][m]==4*pair(rows[0][a],now),'current MP');need(rows[1][m]==2*pair(rows[1][a],old),'historical MP')
   else:raise ValueError('numeric rule')
   rows[0].append(now);rows[1].append(old);zero_alias_seen |= now==2
  target=parse_horn(rows[0][-1],4);need(target[0]=='E','example must close all premise holes')
  expected=eq(decode_term(target[1]),decode_term(target[2]))
  rix=example['symbolic_result_row'];nid=example['symbolic_result']
  need(type(rix) is int and 0<=rix<len(proof) and proof[rix]==expected,'wrong symbolic endpoint')
  need(type(nid) is int and 0<=nid<len(terms) and terms[nid]==expected,'wrong endpoint declaration')
 need(schemas_seen==set(range(12)),'missing schema coverage');need(zero_alias_seen and malformed_term_seen,'missing adversarial examples')
 return {'examples':len(data['examples']),'symbolic_rows':len(proof),'symbolic_nodes':len(terms),'schemas':sorted(schemas_seen),'C00_and_E00_exercised':zero_alias_seen,'unused_term_atoms_exercised':malformed_term_seen}
if __name__=='__main__':
 path=HERE/'current-code-examples.json';data=json.loads(path.read_text());result=verify(data)
 controls=[]
 def reject(name,edit):
  q=copy.deepcopy(data);edit(q)
  try:verify(q,False)
  except (ValueError,KeyError,IndexError,TypeError):controls.append(name);return
  raise RuntimeError('negative control accepted: '+name)
 reject('zero_formula',lambda q:q['examples'][0]['raw_rows'][0].__setitem__('current_hex','0x0'))
 reject('malformed_formula_atom',lambda q:q['examples'][0]['raw_rows'][0].__setitem__('current_hex','0x1'))
 reject('changed_historical_encoding',lambda q:q['examples'][0]['raw_rows'][0].__setitem__('historical_hex',hex(int(q['examples'][0]['raw_rows'][0]['historical_hex'],16)+1)))
 reject('extra_schema',lambda q:q['symbolic_rows'][0].__setitem__('schema',12))
 firstmp=next(i for i,r0 in enumerate(data['symbolic_rows']) if r0['kind']=='MP')
 reject('symbolic_forward_reference',lambda q:q['symbolic_rows'][firstmp].__setitem__('major',firstmp))
 reject('negative_term_parameter',lambda q:q['examples'][0]['raw_rows'][0]['args'].__setitem__(0,-1))
 wrong=next(i for i,row in enumerate(data['symbolic_rows']) if row['conclusion']!=data['examples'][0]['symbolic_result'])
 reject('wrong_symbolic_endpoint',lambda q:q['examples'][0].__setitem__('symbolic_result_row',wrong))
 result.update(status='PASS_STANDALONE_CHECK_NOT_KERNEL_THEOREM',negative_controls_rejected=controls,artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
 (HERE/'current-code-examples-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
