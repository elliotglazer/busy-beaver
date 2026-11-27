"""Bounded full-register diagnostic for the direct31-leaf Q constructor."""
from pathlib import Path
import sys,json,hashlib,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
s,sp=e.s,e.sp
pair=lambda a,b:(a+b)*(a+b+1)//2+b

def rename(t,m):
 if s.leaf(t):return(t[0],m.get(t[1],t[1]))if t[0]in('CI','CD')else t
 return rename(t[0],m),rename(t[1],m)

def direct(i,unsafe=False):
 if not unsafe and i not in(3,4,5):raise ValueError('Only the three certified binder registers3,4,5 are supported')
 move17=rename(e.N['node37'],{6:7})
 copy=rename(e.mac['La'],{5:i})
 move76=rename(e.N['node37'],{1:7})
 return sp.serial([move17,copy,move76,e.N['node64'],('CI',1),('CI',1)])

def run(t,r,fuel=200000):
 whole=sp.serial([t,('CH',None)]);rows=s.sites(whole);g=s.graph_intervals(rows)
 assert g==s.graph_arithmetic(rows)[0]
 a=dict(r);pc=0
 for ticks in range(fuel):
  op,ds=g[pc]
  if op[0]=='halt':return a,ticks
  if op[0]=='increment':a[op[1]]=a.get(op[1],0)+1;pc=ds[0]
  elif op[0]=='decrement':
   k=op[1]
   if a.get(k,0)==0:pc=ds[0]
   else:a[k]-=1;pc=ds[1]
  else:assert op==['identity'];pc=ds[0]
 raise AssertionError('bounded diagnostic fuel exceeded')

def state(body,binder,i,stack):
 a={j:3*j+2 for j in range(1,25)};a[1]=body;a[2]=stack;a[6]=a[7]=0;a[i]=binder;return a

def main():
 results=[];cases=0;max_new=max_old=0
 for i,k in((3,'c'),(4,'b'),(5,'a')):
  new=direct(i);old=sp.serial([e.mac[k],e.mac['Q']])
  assert sp.size(new)==31 and sp.size(old)==55 and s.boundary(new)==(0,0,False)
  for body,binder,stack in itertools.product(range(6),range(6),(0,1,7)):
   before=state(body,binder,i,stack);want=dict(before);want[1]=4*pair(body,binder)+2
   after,n=run(new,before);prior,o=run(old,before)
   assert after==prior==want,(i,body,binder,stack,after,prior,want)
   total=body+binder;assert n==(13*total*total+9*total)//2+6*body+17*binder+9
   max_new=max(max_new,n);max_old=max(max_old,o);cases+=1
  data=s.compact(s.sites(new));file=H/f'k-direct-q31-register{i}.sites.json';file.write_bytes(data)
  results.append({'binder_register':i,'old_leaves':55,'new_leaves':31,'source_sha256':hashlib.sha256(data).hexdigest(),'metrics':s.metrics(new),'touched_registers':sorted({a for _,op,a in s.sites(new)if op in('CI','CD')})})
 # Check the uniform pair-core invariant also with a nonzero initial accumulator.
 paircases=0
 for x,y,z in itertools.product(range(4),repeat=3):
  before=state(y,0,3,7);before[6]=x;before[7]=z
  want=dict(before);want[1]=4*(z+pair(x,y));want[6]=want[7]=0
  after,ticks=run(e.N['node64'],before);assert after==want;paircases+=1
  total=x+y;assert ticks==(13*total*total+9*total)//2+10*y+6*z+3
 rejections=0
 for i in(1,6,7):
  try:direct(i)
  except ValueError:rejections+=1
 assert rejections==3
 alias_controls=[]
 for i in(1,7):
  before=state(2,0,3,7);want=dict(before);want[1]=4*pair(before[1],before[i])+2
  after,_=run(direct(i,True),before);assert after!=want
  alias_controls.append({'binder_register':i,'expected_T':want[1],'actual_T':after[1]})
 dirty=[]
 for j in(6,7):
  before=state(2,1,3,7);before[j]=1;want=dict(before);want[1]=4*pair(2,1)+2
  after,_=run(direct(3),before);assert after!=want;dirty.append(j)
 out={'status':'DIRECT_Q31_FULL_REGISTER_DIAGNOSTIC_PASS','formula':'T :=4*Cantor(old_T,old_reg_i)+2','precondition':'i in{3,4,5};reg6=reg7=0;all other register values arbitrary','postcondition':'Only reg1 changes;all other registers exactly preserved, including W and binder, with6=7=0','cases':cases,'pair_core_general_accumulator_cases':paircases,'max_new_steps':max_new,'max_old_steps':max_old,'unsupported_aliases_rejected':rejections,'unsafe_alias_counterexamples':alias_controls,'dirty_scratch_counterexamples':dirty,'variants':results,'scope':'Small primitive-register source diagnostic plus accompanying uniform loop-invariant proof. No integration into accepted source, no physical allocation or new state count.'}
 (H/'k-direct-q31-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()

