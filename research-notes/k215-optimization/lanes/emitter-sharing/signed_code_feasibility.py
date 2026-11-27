from pathlib import Path
import sys,json,hashlib,itertools,collections,datetime
HERE=Path(__file__).resolve().parent; PA=HERE.parent/'formula-encoding'/'pa196-backend'; OUT=HERE/'signed-code-feasibility';OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(PA));import baseline as e
base=PA/'pa-round2-0-0-h5swap.json'; raw=base.read_bytes();assert hashlib.sha256(raw).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
t=e.s.tree(json.loads(raw));roots,nodes=e.parse(t,503,4209)
def absval(f,v):
 if isinstance(f,str):return 1 if f=='F' else 0 if f=='Z' else min(v[f],2)
 op,a,b=f; x,y=absval(a,v),absval(b,v)
 if op in ('Q','E'):return 2
 if op=='R':return 1 if x==y==0 else 2
 assert op=='I';return (1-x if x<2 else 2) if y==1 else 2
assignments=[dict(zip('abc',vs))for vs in itertools.product(range(5),repeat=3)]
def classify(consequent,guarded):
 vals={absval(consequent,v) for v in assignments if not guarded or (v['c']!=v['a']and v['c']!=v['b'])}
 return 'constant_F' if vals=={1} else 'ordinary_safe' if 1 not in vals else 'runtime_test'
records=[]
for f,lo,hi in nodes:
 if not isinstance(f,tuple)or f[0]!='I':continue
 rec={'call_span':[hi-27,hi],'subformula_span':[lo,hi],'consequent':f[2],'unconditional':classify(f[2],False),'after_valid_bundle_guard':classify(f[2],lo>=2258),'bundle':lo>=2258};records.append(rec)
K=e.I('a',e.I('b','a'));S=e.I(e.I('a',e.I('b','c')),e.I(e.I('a','b'),e.I('a','c')))
def walk(f,p=''):
 if isinstance(f,str):return
 if f[0]=='I':yield p,f
 yield from walk(f[1],p+'0');yield from walk(f[2],p+'1')
ks=[{'schema':n,'path':p,'consequent':f[2],'unconditional':classify(f[2],False)}for n,a in [('K',K),('S',S)]for p,f in walk(a)]
count=lambda rs,key:dict(collections.Counter(r[key]for r in rs))
# A closed unary low-bit toggle. X=register6 initially zero; every other register preserved.
CI=lambda r:('CI',r);CD=lambda r:('CD',r);CB=lambda n:('CB',n);CC=lambda n:('CC',n)
pair_loop=(CD(1),((CD(1),((CI(6),CI(6)),CC(3))),CB(1)))
parity=(pair_loop,CI(6));restore=(CD(6),(CI(1),CC(2)));toggle=(parity,restore)
assert e.s.boundary(toggle)==(0,0,False)
program=(toggle,('CH',None));rows=e.s.sites(program);cfg=e.s.graph_intervals(rows);assert cfg==e.s.graph_arithmetic(rows)[0]
def run(n):
 regs=[31,n,17,19,23,29,0,37,41];before=regs.copy();pc=0;ticks=0
 while True:
  eff,ds=cfg[pc];ticks+=1
  if eff[0]=='halt':break
  if eff[0]=='increment':regs[eff[1]]+=1;pc=ds[0]
  elif eff[0]=='decrement':
   z=regs[eff[1]]==0
   if not z:regs[eff[1]]-=1
   pc=ds[0 if z else 1]
  else:pc=ds[0]
  assert ticks<20*n+100
 before[1]=n^1;assert regs==before,(n,regs,before)
 return ticks
runs=[run(n)for n in range(1001)]
bn=e.sp.nodes(t);nn=e.sp.nodes(toggle)
out={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'base_sha256':hashlib.sha256(raw).hexdigest(),'existing_nonrho8_I_calls':records,'existing_counts_unconditional':count(records,'unconditional'),'existing_counts_valid_guard':count(records,'after_valid_bundle_guard'),'new_KS_calls':ks,'new_KS_counts':count(ks,'unconditional'),'prospective_I_counts':dict(collections.Counter([r['after_valid_bundle_guard']for r in records]+[r['unconditional']for r in ks])),'mp_generic_test_required':True,'toggle':{'metrics':e.s.metrics(toggle),'additional_source_DAG_nodes_against_original':len(nn-bn),'existing_source_nodes_reused':len(nn&bn),'tree':toggle,'both_cfgs_agree':True,'bounded_n_checks':len(runs),'max_n':1000,'ticks_for_1000':runs[-1],'contract':'T := T xor 1; X initially0 and finally0; W and all other registers unchanged','proof_note':'Each full pair removes2 from T and adds2 to X. At termination an even input has T0 and X=n then adds1; an odd input has T0 and X=n-1 and skips add1. Restore moves X to T.','scope':'Microkernel and source-node count only, not literal state saving or a complete signed-code implementation.'}}
(OUT/'result.json').write_text(json.dumps(out,indent=2)+'\n');(OUT/'toggle-sites.json').write_bytes(e.s.compact(e.s.sites(toggle)))
print(json.dumps({k:v for k,v in out.items()if k not in ['existing_nonrho8_I_calls','new_KS_calls','toggle']}));print(json.dumps(out['toggle']))