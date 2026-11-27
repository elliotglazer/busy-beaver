"""Independent finite source/table and coding checks; no TM interpreter/run."""
from pathlib import Path
import hashlib,json,math,re,time
R=Path.cwd()
OUT=Path(__file__).resolve().parent
C=R/'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/native-dense-trace-binding'
V=R/'lanes/q-machine/viable-alternative/q-full218'
M=R/'lanes/bb196-lean-build/pa196'
F=M/'vendor/Foundation/Foundation/FirstOrder/Arithmetic'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def need(c,s):
 if not c: raise AssertionError(s)
def rows(p):
 r={}
 for line in p.read_text().splitlines():
  if not line.strip() or line.startswith('#'):continue
  q,b,w,d,z=line.split();q,b,w,z=map(int,(q,b,w,z))
  need((q,b) not in r and q>=0 and z>=0 and b in (0,1) and w in (0,1) and d in ('L','R'),'row grammar')
  r[q,b]=(w,d,z)
 return r

def conjugate(a,b,m):
 s={q for q,_ in a}
 need(len(s)==218 and set(a)=={(q,r) for q in s for r in (0,1)},'native domain')
 need(set(b)=={(q,r) for q in range(218) for r in (0,1)},'dense domain')
 need(254 not in s and set(m)==s|{254} and set(m.values())==set(range(219)),'total bijection')
 need(m[74]==0 and m[84]==75 and m[254]==218,'three distinguished controls')
 for (q,r),(w,d,z) in a.items():
  need(z in m and b[m[q],r]==(w,d,m[z]),'conjugate transition')

# Independent conditional parser, then symbolic interval propagation. This checks
# all natural controls without a machine execution or bounded-state assumption.
class Tree:
 def __init__(self,body):
  self.t=re.findall(r'\w+|[<=(,)]',body); self.i=0
  need(''.join(self.t)==re.sub(r'\s+','',body),'full token coverage')
 def get(self,w=None):
  t=self.t[self.i];self.i+=1
  if w is not None:need(t==w,'token '+w)
  return t
 def parse(self):
  t=self.get()
  if t=='none':return None
  if t=='some':
   self.get('(');w=self.get();self.get(',');d=self.get();self.get(',');q=int(self.get());self.get(')')
   need(w in ('true','false') and d in ('true','false'),'action bits')
   return ('leaf',int(w=='true'),'R' if d=='true' else 'L',q)
  need(t=='if','if node');h=self.get()
  if h=='q':
   op=self.get();need(op in ('=','<'),'control test');test=(op,int(self.get()))
  else:need(h=='read','read test');test=('bit',)
  self.get('then');a=self.parse();self.get('else');b=self.parse()
  return ('if',test,a,b)
def intervals(tree,bit,lo=0,hi=None):
 if hi is not None and hi<lo:return []
 if tree is None:return [(lo,hi,None)]
 if tree[0]=='leaf':return [(lo,hi,tree[1:])]
 _,test,a,b=tree
 if test[0]=='bit':return intervals(a if bit else b,bit,lo,hi)
 c=test[1]
 if test[0]=='<':
  h=c-1 if hi is None else min(hi,c-1)
  return intervals(a,bit,lo,h)+intervals(b,bit,max(lo,c),hi)
 # Equality splits the false domain on both sides.
 out=[]
 if lo<=c and (hi is None or c<=hi):out+=intervals(a,bit,c,c)
 out+=intervals(b,bit,lo,c-1 if hi is None else min(hi,c-1))
 out+=intervals(b,bit,max(lo,c+1),hi)
 return out

def verify_literal(tree,tab):
 count=0
 for bit in (0,1):
  segments=sorted(intervals(tree,bit),key=lambda z:z[0]);nxt=0
  for lo,hi,v in segments:
   need(lo==nxt,'interval partition')
   if v is not None:
    need(hi is not None,'no infinite working tail')
    for q in range(lo,hi+1):need(tab.get((q,bit))==v,'literal table leaf');count+=1
   else:need(not any(lo<=q and (hi is None or q<=hi) for q,b in tab if b==bit),'none excludes working rows')
   nxt=None if hi is None else hi+1
  need(nxt is None,'unbounded natural coverage')
 need(count==len(tab),'all literal rows consumed')
 return count

def sq(a,b):return b*b+a if a<b else a*a+a+b
def inv(p):
 k=math.isqrt(p);d=p-k*k
 return (d,k) if d<k else (k,d-k)
def vec(xs,pair=sq):
 z=0
 for x in reversed(xs):z=pair(x,z)+1
 return z
def lookup(z,i):
 for _ in range(i):z=inv(max(0,z-1))[1]
 return inv(max(0,z-1))[0]
def check_vector(z,xs):
 need([lookup(z,i) for i in range(len(xs))]==xs,'chronological square Vec')
 need(lookup(z,len(xs))==0,'default zero suffix')

def main():
 start=time.perf_counter()
 need(sha(C/'native-dense-trace-proof-v1.txt')=='87b615a155ad089427da8dac4b4bef0d7e44bbddd297ca5191af703d85269cd2','candidate pin')
 hand=json.loads((C/'handoff-v1.json').read_text())
 pins={}
 for p,h in hand['input_pins'].items():
  need(sha(R/p)==h,'source pin '+p);pins[p]=h
 for p,e in hand['outputs'].items():need(sha(R/p)==e['sha256'],'artifact pin '+p)
 a=rows(V/'machine.native.tm');b=rows(V/'machine.tm')
 order=[74]+sorted({q for q,_ in a}-{74});m=dict(zip(order,range(218)));m[254]=218
 conjugate(a,b,m)
 lean=(R/'lanes/champion-lean-build/project/Q218/Table.lean').read_text()
 body=lean.split('def machine : TMN := fun q read =>',1)[1].split('/--',1)[0].strip()
 parser=Tree(body);tree=parser.parse();need(parser.i==len(parser.t),'complete tree')
 literal=verify_literal(tree,a)
 manifest=json.loads((C/'binding.json').read_text())
 need(manifest['native_to_dense']==[[q,m[q]] for q in order]+[[254,218]],'manifest labels')
 need(manifest['dense_rows']==[[q,r,*b[q,r]] for q in range(218) for r in (0,1)],'manifest rows')
 for xs in ([0],[0,218],[0,1,2],[1,0,1],[0,0,0]):check_vector(vec(xs),list(xs))
 for n in range(65):need(sq(*inv(n))==n,'inverse square')
 negatives=[]
 def reject(label,f):
  try:f()
  except (AssertionError,KeyError):negatives.append(label);return
  raise AssertionError('accepted negative '+label)
 z=m.copy();z[74],z[84]=z[84],z[74];reject('root substituted for blank',lambda:conjugate(a,b,z))
 z=m.copy();z[254]=217;reject('terminal made working',lambda:conjugate(a,b,z))
 for field in range(3):
  bad=b.copy();r=list(bad[0,0]);r[field]=1-r[0] if field==0 else ('R' if r[1]=='L' else 'L') if field==1 else (r[2]+1)%219;bad[0,0]=tuple(r)
  reject('changed action field '+str(field),lambda bad=bad:conjugate(a,bad,m))
 bad=b.copy();bad[218,0]=(0,'R',218);reject('outgoing terminal row',lambda:conjugate(a,bad,m))
 bad=a.copy();r=list(bad[74,0]);r[0]=1-r[0];bad[74,0]=tuple(r);reject('literal row drift',lambda:verify_literal(tree,bad))
 reject('Cantor adjoin substituted',lambda:check_vector(vec([1,2],lambda x,y:(x+y)*(x+y+1)//2+y),[1,2]))
 reject('reversed vector',lambda:check_vector(vec([218,0]),[0,218]))
 reject('old terminal 196',lambda:need(lookup(vec([0,218]),1)==196,'terminal'))
 reject('empty vector nonzero default',lambda:need(lookup(0,7)==218,'zero tail'))
 bitcode=lambda xs:sum(v*(2**i) for i,v in enumerate(xs))
 need(bitcode([1,0,1,0,0])==bitcode([1,0,1]),'blank suffix quotient')
 reject('reversed bit significance',lambda:need(bitcode([1,0])==bitcode([0,1]),'head is low bit'))
 reject('left-move bit order',lambda:need(2*(2*2+1)+0==2*(2*2+0)+1,'read neighbor before written cell'))
 need(218 not in {q for q,_ in b} and 254 not in {q for q,_ in a},'terminal missing rows')
 # Independent supporting definitions not pinned by the candidate manifest.
 for p in [F/'HFS/Seq.lean',F/'Exponential.lean']:
  pins[p.relative_to(R).as_posix()]=sha(p)
 receipt={'status':'PASS_INDEPENDENT_FINITE_BINDING_CONTROLS','candidate_sha256':sha(C/'native-dense-trace-proof-v1.txt'),'checker_sha256':sha(Path(__file__)),'input_pins':pins,'complete_action_rows':literal,'control_map':{'74':0,'84':75,'254':218},'literal_function_check':'Complete syntactic parse; disjoint symbolic intervals cover all Nat for each bit','negative_controls':negatives,'elapsed_seconds':time.perf_counter()-start,'producer_helpers_imported':False,'machine_run':False,'Lean_build':False,'limits':'Finite binding and coding controls only; conventional all-input argument is audited in review-note-v1.txt.'}
 (OUT/'review-receipt-v1.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8')
 print(json.dumps({k:v for k,v in receipt.items() if k!='input_pins'},indent=2))
 print('receipt_sha256',sha(OUT/'review-receipt-v1.json'))
if __name__=='__main__':main()
