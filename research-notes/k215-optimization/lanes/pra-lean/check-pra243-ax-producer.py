"""Exact PRA243 AX primitive bindings and symbolic head computation."""
from pathlib import Path
import sys,json,hashlib,time,importlib.util
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[2];OWN=Path(__file__).resolve().parent
PA=ROOT/'lanes/bb196-lean-build/pa196'
CP=ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L/source.sites.json'
BP=ROOT/'lanes/formula-encoding/pa196-backend/sites196.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def resolve(rows):
 def locate(p):
  for i,(path,_,_)in enumerate(rows):
   if path.startswith(p)or(p.startswith(path)and all(x=='0'for x in p[len(path):])):return i
  raise AssertionError(('unresolved',p))
 def cut(p,b,k):
  if k==0:return p
  for j in range(len(p)-1,-1,-1):
   if p[j]==b:
    k-=1
    if k==0:return p[:j]
  raise AssertionError(('bad cut',p,b,k))
 def after(p):
  j=p.rfind('0')
  return None if j<0 else locate(p[:j]+'1'+'0'*(len(p)-j-1))
 g=[]
 for p,op,a in rows:
  ds=[after(p)]if op=='CI'else[after(cut(p,'0',1)),after(p)]if op=='CD'else[after(cut(p,'0',a))]if op=='CB'else[locate(cut(p,'1',a))]if op=='CC'else[]
  assert op in('CI','CD','CB','CC','CH') and all(x is not None for x in ds)
  g.append(ds)
 return g
def sig(rows,g,lo,hi):
 ans=tuple((r[1]if r[1]in('CI','CD','CH')else'JUMP',r[2]if r[1]in('CI','CD')else None,tuple(t-lo for t in g[i]))for i,r in enumerate(rows[lo:hi],lo))
 assert all(0<=t<=hi-lo for _,_,ts in ans for t in ts)
 return ans
def add(a,b):
 if a==0:return b
 if b==0:return a
 if isinstance(a,int)and isinstance(b,int):return a+b
 if isinstance(b,int)and isinstance(a,tuple)and a[0]=='add'and isinstance(a[2],int):return('add',a[1],a[2]+b)
 return('add',a,b)
def I(a,b):
 if isinstance(a,int)and isinstance(b,int):return 4*((a+b)*(a+b+1)//2+b)
 return('I',a,b)
C=I; E=lambda a,b:add(I(a,b),2);P=lambda a,b:add(I(a,b),3);It=E
def main():
 start=time.monotonic()
 assert sha(CP)=='6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c'
 assert sha(BP)=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
 cr=json.loads(CP.read_text());br=json.loads(BP.read_text());cg=resolve(cr);bg=resolve(br)
 assert len(cr)==3954 and len(br)==3812
 sys.path.insert(0,str(ROOT/'lanes/formula-encoding/pa196-backend'));import baseline
 assert br==[list(r)for r in baseline.rows]
 upstream=ROOT/'lanes/formula-encoding/pa196-backend/upstream/PA196/Program.lean'
 assert upstream.read_text(encoding='utf-8')==(PA/'PA196/Program.lean').read_text(encoding='utf-8')
 templates={'push':(50,69),'copyH':(69,76),'copyD':(95,102),'copyA':(389,396),'cons':(102,129),'incT':(129,130),'readH':(131,145),'readD':(224,238)}
 reference={k:sig(br,bg,*v)for k,v in templates.items()}
 ops=[];at=50
 while at<3800:
  possible=[]
  for k,(lo,hi)in templates.items():
   end=at+hi-lo
   if end>3800:continue
   try:actual=sig(cr,cg,at,end)
   except AssertionError:continue
   if actual==reference[k]:possible.append((k,end))
  assert len(possible)==1,(at,possible)
  op,end=possible[0];ops.append((op,at,end));at=end
 assert at==3800
 t='T';a='A';d='d';h='h';fields=['y','x'];stack=[];snap={}
 for op,lo,hi in ops:
  if op=='push':stack.insert(0,t);t=0
  elif op=='cons':assert stack,lo;t=I(stack.pop(0),t)
  elif op=='incT':t=add(t,1)
  elif op=='copyA':t=add(t,a)
  elif op=='copyD':t=add(t,d)
  elif op=='copyH':t=add(t,h)
  elif op=='readH':h=add(h,fields.pop(0))
  elif op=='readD':d=add(d,fields.pop(0))
  else:raise AssertionError(op)
  if hi in(69,71,85,99,3800):snap[hi]=(t,list(stack),a,d,h,list(fields))
 A='A';D=add('d','x');H=add('h','y')
 identity=P(1,9);base=P(0,identity);advance=P(C(5,1),9)
 # Exact current Meaning's11 retained schemas, chronological producer order.
 axes=[
 E(C(C(D,H),A),C(D,C(H,A))),
 E(C(0,D),0),
 E(C(1,P(D,H)),D),
 E(C(9,P(D,H)),H),
 E(C(It(D,H),base),D),
 E(C(It(D,H),advance),C(H,It(D,H))),
 I(E(A,D),I(E(A,H),E(D,H))),
 I(E(D,H),E(C(D,A),C(H,A))),
 I(E(D,H),E(C(A,D),C(A,H))),
 I(E(C(1,D),C(1,H)),I(E(C(9,D),C(9,H)),E(D,H))),
 I(E(C(D,base),H),I(E(C(D,advance),C(A,D)),E(D,It(H,A))))]
 assert E(0,5)==82 and I(82,1)==13948
 assert t==13948 and stack==list(reversed(axes))+[2,'T']
 assert (a,d,h,fields)==('A',D,H,[])
 assert snap[71][:2]==(2,['T']) and snap[99][:2]==(2,['T'])
 assert snap[85][3:]==('d',H,['x']) and snap[99][3:]==(D,H,[])
 for old in range(3658,3693):
  new=old+142
  assert cr[new][1:]==br[old][1:] and cg[new]==[x+142 for x in bg[old]]
 assert cg[3834]==[3941] and cg[3941]==[25]
 # Source-level negative controls: preserve all row labels but break one consumed edge.
 mutant=[list(x)for x in cg];mutant[50]=[mutant[50][0]+1,mutant[50][1]]
 assert sig(cr,mutant,50,69)!=reference['push']
 assert stack!=axes+[2,'T'] and stack!=list(reversed(axes))+['T']
 assert stack!=list(reversed(axes))+[2,2,'T']
 assert t!=268
 paths=['M6/Source/AXMacro.lean','M6/Source/AXMacroSound.lean','M6/Source/AXMacroPlan.lean','M6/Source/AXSymbolic.lean','M6/Source/AXPushParamSteps.lean','M6/Source/AXPushParam.lean','M6/Source/UnpairPartialSteps.lean','M6/Source/AXPairSteps.lean','M6/Source/AXPair.lean','M6/Source/AXTimes4.lean','M6/Source/AXCons.lean','M6/Source/CopyToT.lean','M6/Source/AXGateCompareSteps.lean','M6/Source/AXGateCompare.lean','PA196/Source/Readers.lean','PA196/Source/AXBindings/B000.lean','PA196/Source/AXBindings/B001.lean','PA196/Source/AXGate.lean','PA196/Program.lean','M6/Source/Syntax.lean','M6/Source/Semantics.lean']
 inputs=[CP,BP,upstream,Path(baseline.__file__),Path(baseline.s.__file__),ROOT/'lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean',Path(__file__)]+[PA/x for x in paths]
 result={'status':'EXACT_PRA243_AX_BINDING_AND_SYMBOLIC_IDENTITY_PASS_NOT_LEAN','entry_pc':50,'macro_exit_pc':3800,'guard_entry_pc':3800,'guard_exit_pc':3941,'return_target':25,'macro_count':len(ops),'macro_row_count':3750,'guard_rows':35,'guard_relocation':142,'counts':{k:sum(op==k for op,_,_ in ops)for k in templates},'templates':templates,'macro_blocks':ops,'source_fields_y_then_x':True,'input_caches_offset':{'D':'d+x','H':'h+y'},'chronological_axes':axes,'stack_top_first':'reverse(axes11) ++ [2,old_top] over arbitrary bottom','gate_before_collision':13948,'gate_after_collision':'0 iff A=D or A=H;13948 otherwise','full_guard_scratch_cleanup':'A=Dcache=Hcache=X=Y=0','snapshots':snap,'negative_controls':['changed push branch target','reversed producer order','missing dummy','old duplicate dummy','stale bridge268'],'pins':[{'path':str(p.relative_to(ROOT)).replace('\\','/'),'sha256':sha(p)}for p in inputs],'seconds':time.monotonic()-start}
 assert result['seconds']<25
 raw=(json.dumps(result,indent=2)+'\n').encode('utf-8');assert len(raw)<3*1024**2
 out=OWN/'pra243-ax-producer-check.json';out.write_bytes(raw)
 print(json.dumps({k:result[k]for k in('status','entry_pc','macro_exit_pc','guard_exit_pc','macro_count','counts','seconds')}));print(sha(out),len(raw))
if __name__=='__main__':main()
