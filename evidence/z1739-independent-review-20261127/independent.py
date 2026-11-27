"""Z1739 independent finite review. Uses serialized JSON, image and literal rows only."""
from pathlib import Path
from hashlib import sha256
import sys,json,itertools
root=Path(sys.argv[1]);old=Path(sys.argv[2]);here=Path(__file__).resolve().parent
def get(n):return (root/n).read_bytes()
pins={}
for line in get('SHA256SUMS.txt').decode().splitlines():
 h,n=line.split('  ',1);assert sha256(get(n)).hexdigest()==h;pins[n]=h
for n in ('rules.mjs','rules.json','table.mjs','stored.mjs','research/header.mjs','research/partial.mjs','research/check-glue.mjs'):
 assert get('frozen/'+n)==(old/n).read_bytes(),n
spec=json.loads(get('frozen/rules.json'));cs=json.loads(get('coding.json'));vm=json.loads(get('program.json'))
order=vm['order'];program=vm['program'];assert sorted(order)==list(range(11))
shapes={'Z':'0','S':'10a','F':'0','I':'101ab','A':'1101001ab','M':'11001ab','E':'1110001ab',
 'Th':'1100a','W':'110100a','N':'10a','D':'1110001ab','NF':'110101001ab','VS':'111001001a1b1cd','Sub':'110110001a1b1cd'}
def flatten(t):
 if type(t)==str:return [t]
 out=[]
 for s in shapes[t[0]]:
  out+= [int(s)]if s in '01'else flatten(t[1+ord(s)-ord('a')])
 return out
codes=cs['codes'];records=cs['records']
assert set(codes)==set(['0','1','00101','P','Q','G','E']+['C'+str(i) for i in range(6)])
assert len(set(codes.values()))==len(codes)and not any(b.startswith(a)for a in codes.values()for b in codes.values()if a!=b)
assert sum(2**(8-len(x))for x in codes.values())==256
rom=list(get('rule-image.bin'));assert all(x in (0,1)for x in rom)and rom==[int(x)for r in records for x in r]
assert spec['goal']==['Th',['F']]and len(records)==len(spec['rules'])==46
grammar=[];nops=phrases=0
for r,rec in zip(spec['rules'],records):
 parts=[flatten(t)for t in [r['head'],*r['premises']]]
 names=list(dict.fromkeys(x for p in parts for x in p if type(x)==str))
 emit=lambda p:[str(x)if type(x)==int else 'C'+str(len(names)-1-names.index(x))for x in p[::-1]]
 prim=['P']*len(names)+emit(parts[0])+['Q']
 for p in parts[:0:-1]:prim+=emit(p)+['G']
 prim+=['E'];ops=[];pos=0
 while pos<len(rec):
  hits=[(k,v)for k,v in codes.items()if rec.startswith(v,pos)];assert len(hits)==1
  k,v=hits[0];pos+=len(v);ops.extend(list(k)if k=='00101'else[k]);phrases+=int(k=='00101')
 assert prim==ops;nops+=len(ops);grammar.append((parts,names))
assert(nops,phrases,len(rom))==(2704,130,5515)
N=lambda n:['Z']if n==0 else['S',N(n-1)]
a,b,c,d=map(N,range(4))
I=lambda p,q:['I',p,q];M=lambda a,b:['M',a,b];E=lambda a,b:['E',a,b];A=lambda x,p:['A',x,p];F=['F']
neg=lambda p:I(p,F);And=lambda p,q:neg(I(p,neg(q)));Or=lambda p,q:I(neg(p),q);Iff=lambda p,q:And(I(p,q),I(q,p))
Ex=lambda x,p:neg(A(x,neg(p)))
fixed=[A(a,A(b,I(A(c,Iff(M(c,a),M(c,b))),E(a,b)))),
 Ex(a,A(b,neg(M(b,a)))),A(a,A(b,Ex(c,A(d,Iff(M(d,c),Or(E(d,a),E(d,b))))))),
 A(a,Ex(b,A(c,Iff(M(c,b),Ex(d,And(M(d,a),M(c,d))))))),
 A(a,Ex(b,A(c,Iff(M(c,b),A(d,I(M(d,c),M(d,a))))))),
 Ex(a,And(Ex(b,And(M(b,a),A(c,neg(M(c,b))))),A(b,I(M(b,a),Ex(c,And(M(c,a),A(d,Iff(M(d,c),Or(M(d,b),E(d,b)))))))))),
 A(a,I(Ex(b,M(b,a)),Ex(b,And(M(b,a),A(c,I(M(c,b),neg(M(c,a))))))))]
assert [(r['head'],r['premises'])for r in spec['rules'][38:45]]==[(['Th',t],[])for t in fixed]
x,y,z,p='x','y','z','a';sep=spec['rules'][45]
assert sep['head']==['Th',Ex(y,A(x,Iff(M(x,y),And(M(x,z),p))))]
assert sep['premises']==[['N',x],['N',y],['N',z],['W',p],['D',x,y],['D',x,z],['D',y,z],['NF',y,p]]
def op(q,st):
 rw=program[q];v=st[rw[1]]
 if rw[0]=='push':v.append(rw[2]);return rw[3]
 return rw[2 if not v else 3+v.pop()]
ids=[i for i,r in enumerate(program)if r[0]=='pop'and r[1]==order.index(2)and r[2]=='HALT']
assert len(ids)==1;dispatch=ids[0]
def init(goal,inp):
 st=[[] for i in range(11)]
 for j,f in [(1,inp),(2,goal),(7,rom),(8,[0,1,0,0]),(0,[1,0])]:st[order.index(j)]=list(reversed(f))
 return st
probe=init([0],[]);q=dispatch
for j in range(70000):
 rw=program[q]
 if rw[0]=='pop' and rw[1]==order.index(1) and not probe[rw[1]]:reject=rw[2];break
 q=op(q,probe)
else:raise AssertionError
def run(goal,inp):
 st=init(goal,inp);q=op(dispatch,st)
 for j in range(1000000):
  if q in (reject,dispatch,'HALT'):break
  q=op(q,st)
 else:raise AssertionError
 return q,[st[order.index(i)][::-1]for i in range(11)]
def tree(n,k):
 if not n:return [0]
 l=k%(n);return [1]+tree(l,k//3+1)+tree(n-1-l,k+3)
positive=negatives=0
for i,(parts,names)in enumerate(grammar):
 for j in range(3):
  fields=[tree((7*n+j*3)%16,(i+1)*13+j+n)for n in range(len(names))]
  splice=lambda xs:[b for x in xs for b in([x]if type(x)==int else fields[names.index(x)])]
  g=splice(parts[0]);tail=[0,1,0,0];inp=[1]*i+[0]+sum(fields,[]); suffix=[0,1,1,0]
  q,st=run(g+tail,inp+suffix)
  assert q==dispatch and st[1]==suffix and st[2]==sum((splice(t)for t in parts[1:]),[])+tail
  assert st[0]==[1,0] and st[7]==rom and st[8]==sum(fields[::-1],[]) and all(not st[k]for k in (3,4,5,9,10))
  positive+=1
  assert run(g+tail,inp[:-1])[0]==reject and run([g[0]^1]+g[1:]+tail,inp)[0]==reject;negatives+=2
assert run([0],[1]*46+[0])[0]==reject;negatives+=1
table=[]
for line in get('z1739.tm').decode().splitlines():
 q,b,w,d,t=line.split();assert (int(q),int(b))==divmod(len(table),2)
 table.append((int(w),1 if d=='R'else-1,int(t)))
assert len(table)==3478
pr=json.loads(get('pool-certificate.json'));mp=pr['map'];assert pr['raw']==2116 and pr['final']==1739;offset=1103
def step(q,h,t):
 w,d,s=table[2*q+(h in t)]
 if w:t.add(h)
 else:t.discard(h)
 return s,h+d
def encoded(v):
 logical=[s for word in v for s in [1,*[2+b for b in word]]]+[1]
 return {j for j,v in enumerate([v for s in logical for v in (s>>1,s&1)])if v}
baseline=[[] for _ in range(11)];baseline[order.index(7)]=rom
q,h,ones=0,0,set()
for n in range(661265):q,h=step(q,h,ones)
assert h==-11059 and q==mp[offset]
assert {j-h for j in ones if j>=h}==encoded(baseline)
assert len([j for j in ones if j<h-2])==804 and h-1 not in ones and h-2 not in ones
for n in range(2):q,h=step(q,h,ones)
assert q==mp[offset+2+vm['start']]and h==-11061
# The emitter assigns numbers by group and then control number. Here ASCII and locale orders coincide:
# suffixes '0'..'10' and fixed group strings have the same sorting order in this dataset.
group=lambda q:('pop'if program[q][0]=='pop'else 'push'+str(program[q][2]))+':'+str(program[q][1])
address=list(sorted(range(len(program)),key=lambda q:(group(q),q)))
physical=0;maximum=0
for i,r in enumerate(program):
 for j in range(6):
  st=[[(s+t+i)%2 for t in range((s+2*i+3*j)%6)]for s in range(11)]
  st[r[1]]=[[],[0],[1],[1,0,1],[0,0,1,0,1],[1,1,0,1,0,0]][j]
  data=encoded(st);left={-10,-12,-18};scratch={-3-k for k in range(7)if (i*67+j*41)&(1<<k)}
  tape=data|left|scratch;q,h=mp[offset+2+i],-2
  if r[0]=='push':st[r[1]].insert(0,r[2]);next=r[3]
  else:next=r[2]if not st[r[1]]else r[3+st[r[1]].pop(0)]
  want=1739 if next=='HALT'else mp[offset+2+next]
  for steps in range(1,3400):
   q,h=step(q,h,tape)
   if h==-2 and q==want:
    exp=encoded(st)|left|{-3-k for k in range(7)if address.index(i)&(1<<k)}
    if tape==exp:break
  else:raise AssertionError((i,j,'literal operand contract'))
  physical+=1;maximum=max(maximum,steps)
result=dict(pinned=len(pins),old_frozen_files_identical=7,rules=len(records),phrase_occurrences=phrases,expanded_operations=nops,image_bits=len(rom),
 fixed_set_axioms=7,full_separation=True,semantic_tests=positive,semantic_negatives=negatives,literal_startup_steps=661267,
 complete_stack_operation_tests=physical,largest_literal_macro=maximum,literal_sha256=pins['z1739.tm'])
(here/'independent-receipt.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
print(json.dumps(result))
