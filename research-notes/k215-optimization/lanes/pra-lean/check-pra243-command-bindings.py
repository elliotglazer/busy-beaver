"""Exact current PRA243 non-AX command rows and uniform m12 word identities."""
from pathlib import Path
import hashlib,json,time,sys,importlib.util
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[2];OWN=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(n,p):
 s=importlib.util.spec_from_file_location(n,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def main():
 began=time.monotonic()
 axp=OWN/'check-pra243-ax-producer.py';assert sha(axp)=='6085b8b8cbe546407dcfdc456ccea08f5f7cd634fd70642605f696e5ed483470'
 ax=load('pra_ax_binding',axp);assert sha(ax.CP)=='6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c'
 cr=json.loads(ax.CP.read_text());br=json.loads(ax.BP.read_text());cg=ax.resolve(cr);bg=ax.resolve(br)
 def pc(i):
  if i<=50:return i
  assert i>=3693,i
  return i+142
 ids=list(range(50))+list(range(3693,3812))
 for i in ids:
  j=pc(i)
  assert cr[j][1:]==br[i][1:] and cg[j]==[pc(k)for k in bg[i]],(i,j)
 assert cg[48]==[3942,49] and cg[49]==[3835,50] and cg[3941]==[25] and cg[3953]==[0]
 assert cr[10][1:]==['CH',None]
 sys.path.insert(0,str(ROOT/'lanes/q-machine'));import check_q_pa_words as w
 w.M=12;w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(11,0,-1)]+[2]
 w.gate=lambda c,D,H:0 if c==D or c==H else 13948 if all(isinstance(x,int)for x in(c,D,H))else w.Code('gate',(c,D,H))
 w.POP=[w.AX(0,0,0)]+[w.SHIFT]*14;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*12+[w.MP(0)]
 w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*13+[w.MP(0)]
 t,st,d,h,z,D,H,c,q=[w.var(x)for x in('t','st','d','h','z','D','H','c','q')]
 assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
 assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
 assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
 words=[{'name':'POP','commands':len(w.POP)},{'name':'PUSH','commands':len(w.PUSH)},{'name':'DISCARD','commands':len(w.DISCARD)}]
 for j in range(1,12):
  cmd=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(12-j)
  assert w.run(cmd,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
  words.append({'name':'head'+str(j),'chronological_schema':12-j,'commands':len(cmd)})
 bridge=w.DISCARD+[w.AX(1,0,0)]+w.pops(13)
 assert w.run(bridge,(t,st,0,0))==(13948,st,0,0)
 words.append({'name':'bridge','commands':len(bridge)})
 for ant in(0,1,w.var('antecedent_ge2',True)):
  cmd=[w.SHIFT,w.SHIFT,w.MP(q),w.AX(q,0,0)]+[w.SHIFT]*14
  assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,q),st)),0,0))==(None if ant==1 else(q,st,0,0))
  words.append({'name':'MPcase'+str(ant),'commands':len(cmd)})
 assert len(words)==18
 # Stale exponents must not silently supply the new compiler.
 oldpop=[w.AX(0,0,0)]+[w.SHIFT]*15
 try: bad=w.run(oldpop,(t,w.cons(z,st),d,h))
 except AssertionError:bad=None
 assert bad!=(t,st,0,z)
 pa=ROOT/'lanes/bb196-lean-build/pa196'
 names=['M6/Source/Enumeration.lean','M6/Source/Cantor.lean','M6/Source/S36Drain.lean','PA196/Source/FetchPrefixBinding.lean','PA196/Source/FetchPrefix.lean','PA196/Source/FetchDecode.lean','PA196/Source/Readers.lean','PA196/Source/Dispatch.lean','PA196/Source/S36Binding.lean','PA196/Source/S36Lift.lean','PA196/Source/NIPBinding.lean','PA196/Source/NIPGuard.lean','PA196/Source/StackDecode.lean','PA196/Source/MPField.lean','PA196/Source/MPPush.lean','PA196/Source/MPCopy.lean','PA196/Source/MPCons.lean','PA196/Source/MPPrelude.lean','PA196/Source/MPGuard.lean','PA196/Source/MPSuccessPush.lean','PA196/Source/MPStore.lean','PA196/Source/MPCommand.lean']
 inputs=[Path(__file__),axp,ax.CP,ax.BP,Path(w.__file__),OWN/'pra243-ax-producer-source.txt']+[pa/n for n in names]
 result={'status':'EXACT_PRA243_COMMAND_BINDINGS_AND_UNIFORM_WORD_IDENTITIES_PASS_NOT_LEAN','rows_checked':len(ids),'binding_rows':[{'old':i,'current':pc(i),'opcode':cr[pc(i)][1:],'successors':cg[pc(i)]}for i in ids],'MP_interval':[3835,3941],'AX_return':3941,'Shift_interval':[3942,3954],'dispatch_48':[3942,49],'dispatch_49':[3835,50],'word_identities':words,'negative_control':'stale15-Shift POP rejected','pins':[{'path':p.relative_to(ROOT).as_posix(),'sha256':sha(p)}for p in inputs],'seconds':time.monotonic()-began}
 assert result['seconds']<25
 p=OWN/'pra243-command-bindings-check.json';s=json.dumps(result,indent=2)+'\n';assert len(s.encode())<3*1024**2;p.write_text(s,encoding='utf-8')
 print(json.dumps({k:result[k]for k in('status','rows_checked','MP_interval','Shift_interval','seconds')}));print(sha(p),len(s))
if __name__=='__main__':main()
