"""Independent full transition-decision-tree parser; static equations, no machine execution."""
from pathlib import Path
import re,json,hashlib,time
T0=time.perf_counter();ROOT=Path.cwd();HERE=Path(__file__).resolve().parent
P=ROOT/'lanes/champion-lean-build/project/Q218/Table.lean';T=ROOT/'lanes/q-machine/viable-alternative/q-full218/machine.native.tm'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(P)=='a00853be8cac15f4cabeec614c90794a22e0b0519ea0537d1f68604baa421824'
assert sha(T)=='c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'
s=P.read_text().split('def machine : TMN := fun q read =>',1)[1].split('/-- The 218 listed working labels',1)[0]
lines=[x for x in s.splitlines()if x.strip()];at=0;constants=[];leaves=0
pattern=r'if read then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)'
def parse(inline=None):
 global at,leaves
 if inline is None:
  line=lines[at];at+=1;text=line.strip();indent=len(line)-len(line.lstrip())
 else:text=inline;indent=-1
 if text=='none':return None
 m=re.fullmatch(pattern,text)
 if m:
  leaves+=1;w1,d1,q1,w0,d0,q0=m.groups();return('rows',(int(w0=='true'),d0=='true',int(q0)),(int(w1=='true'),d1=='true',int(q1)))
 m=re.fullmatch(r'if q ([<=]) (\d+) then',text);assert m,text
 op,n=m[1],int(m[2]);constants.append(n);yes=parse()
 line=lines[at];at+=1;assert len(line)-len(line.lstrip())==indent and line.strip().startswith('else')
 tail=line.strip()[4:].strip();no=parse(tail)if tail else parse();return(op,n,yes,no)
ast=parse();assert at==len(lines)and leaves==218

def lookup(q,b,n):
 if n is None:return None
 if n[0]=='rows':return n[b+1]
 return lookup(q,b,n[2]if(q<n[1]if n[0]=='<'else q==n[1])else n[3])
table={}
for line in T.read_text().splitlines():
 if line.startswith('#'):continue
 q,b,w,d,t=line.split();table[int(q),int(b)]=(int(w),d=='R',int(t))
bound=max(constants)
for q in range(bound+2):
 for b in(0,1):assert lookup(q,b,ast)==table.get((q,b))
assert all(lookup(bound+1,b,ast)is None for b in(0,1))
result={'status':'PASS_INDEPENDENT_FULL_LOOKUP','checker_sha256':sha(Path(__file__)),'table_lean_sha256':sha(P),'native_table_sha256':sha(T),'row_pair_leaves':leaves,'maximum_condition_constant':bound,'all_natural_q_justification':'All larger q have the same false outcomes for every numerical comparison as maxConstant+1.','seconds':time.perf_counter()-T0}
(HERE/'full-lookup-receipt-v1.json').write_bytes((json.dumps(result,indent=2)+'\n').encode());print(json.dumps(result));print('receipt_sha256',sha(HERE/'full-lookup-receipt-v1.json'))
