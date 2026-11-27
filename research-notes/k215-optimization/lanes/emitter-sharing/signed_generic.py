from pathlib import Path
import sys,json,hashlib,collections,itertools,datetime
HERE=Path(__file__).resolve().parent;PA=HERE.parent/'formula-encoding'/'pa196-backend';PAIR=HERE.parent/'formula-encoding'/'pair-reverse';OUT=HERE/'signed-code-feasibility';sys.path[:0]=[str(PA),str(PAIR)];import baseline as e
from experiment import local_cfg,run,cantor
r=json.loads((OUT/'result.json').read_text());toggle=e.s.tree(json.loads((OUT/'toggle-sites.json').read_text()))
CI=lambda n:('CI',n);CD=lambda n:('CD',n);CB=lambda n:('CB',n);CC=lambda n:('CC',n)
scale8=(CD(7),((e.N['node61'],e.N['node61']),CC(2)))
tag6=(e.N['node61'],e.N['node60'])
ordinary=e.sp.serial([e.N['node17'],e.N['node46'],scale8,tag6])
negative=e.sp.serial([e.N['node17'],e.N['node42'],toggle])
def case_zero(z,nz):return ((CD(1),(nz,CB(1))),z)
generic=case_zero(ordinary,case_zero(negative,e.sp.serial([CI(1),CI(1),ordinary])))
for q in [ordinary,negative,generic]:assert e.s.boundary(q)==(0,0,False);assert e.s.graph_intervals(e.s.sites((q,('CH',None))))==e.s.graph_arithmetic(e.s.sites((q,('CH',None))))[0]
cfg=local_cfg(generic)
def I(a,b):return a^1 if b==1 else 8*cantor(a,b)+6
checks=[];maximum=0
for a,b,w in itertools.product(range(8),range(8),(0,3)):
 inp=[31,b,cantor(a,w),19,23,29,0,0,41];got,steps=run(cfg,inp);want=inp.copy();want[1]=I(a,b);want[2]=w;assert got==want,(a,b,w,got,want);maximum=max(maximum,steps)
 checks.append([a,b,w,I(a,b)])
# Exact original MP primitive graph; substitute only the new local builder at its constructor call.
oldg=e.s.graph_intervals(e.rows)
assert e.flat(e.s.tree(e.rows))[3733:3760]==e.flat(e.mac['I'])
for i,(eff,ds)in enumerate(oldg):
 if 3733<=i<3760:continue
 assert not any(3733<j<3760 for j in ds),(i,ds)
def mp(inp):
 regs=list(inp);pc=3693;count=0
 while pc!=25:
  count+=1;assert count<100000,(inp,pc)
  if pc==3733:pc=('g',0)
  if isinstance(pc,tuple):
   op,a,ds=cfg[pc[1]]
   if op=='CI':regs[a]+=1;nxt=ds[0]
   elif op=='CD':
    nz=regs[a]>0
    if nz:regs[a]-=1
    nxt=ds[int(nz)]
   else:nxt=ds[0]
   pc=3760 if nxt is None else ('g',nxt)
  else:
   eff,ds=oldg[pc]
   if eff[0]=='increment':regs[eff[1]]+=1;pc=ds[0]
   elif eff[0]=='decrement':
    nz=regs[eff[1]]>0
    if nz:regs[eff[1]]-=1
    pc=ds[int(nz)]
   else:assert eff[0]=='identity';pc=ds[0]
 return regs,count
mpchecks=[];mpmax=0
for a,b,w,off in itertools.product((0,1,2,6,7),(0,1,2,6,7),(0,3),(0,1)):
 conclusion=b+off;code=I(a,conclusion)
 for h in (code,code+1):
  inp=[31,a,w,19,b,h,0,0,cantor(off,4)];got,n=mp(inp);want=inp.copy();want[1]=conclusion if code==h else 0;want[2]=cantor(0,w)if code==h else w;want[4]=conclusion;want[5]=0;want[8]=4
  assert got==want,(inp,got,want);mpmax=max(mpmax,n);mpchecks.append([a,b,off,h,code==h])
base=e.s.tree(json.loads((PA/'pa-round2-0-0-h5swap.json').read_text()));bn=e.sp.nodes(base)
regions=[(145,224),(238,503)]; occ=collections.defaultdict(list)
def walk(q,i=0):
 z=i+e.sp.size(q);occ[q].append([i,z])
 if not e.s.leaf(q):walk(q[0],i);walk(q[1],i+e.sp.size(q[0]))
walk(base)
inside=lambda i,j:any(lo<=i and j<=hi for lo,hi in regions)
exclusive=[q for q,spans in occ.items()if all(inside(i,j)for i,j in spans)]
inside_nodes={q for q,spans in occ.items()if any(inside(i,j)for i,j in spans)}
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'encoding':'I(a,1)=a xor1; I(a,b)=8*Cantor.pair(a,b)+6 for b!=1','ordinary':{'metrics':e.s.metrics(ordinary),'new_DAG_nodes_vs_K214':len(e.sp.nodes(ordinary)-bn)},'negative_stack_branch':{'metrics':e.s.metrics(negative),'new_DAG_nodes_vs_K214':len(e.sp.nodes(negative)-bn)},'generic':{'metrics':e.s.metrics(generic),'new_DAG_nodes_vs_K214':len(e.sp.nodes(generic)-bn),'checked_inputs':len(checks),'max_primitive_steps':maximum,'small_codes_explicit':[[a,b,I(a,b)]for a,b in itertools.product((0,1,6,7),repeat=2)]},'mp':{'builder_source_span':[3733,3760],'local_graph_span':[3693,3800],'tested_cases':len(mpchecks),'max_primitive_steps':mpmax,'success_and_failure_extraction_checked':True,'additional_dispatch_or_comparison_code':0,'note':'The existing equality comparison is valid unchanged once generic I builds the normalized expected code. This is an exact local primitive-graph splice, not a full source/table rewrite.'},'rho8':{'formula_regions':regions,'preserved_input_read_regions':[[131,145],[224,238]],'expanded_formula_instructions':sum(hi-lo for lo,hi in regions),'source_nodes_occurring_in_regions':len(inside_nodes),'source_nodes_exclusive_to_regions':len(exclusive),'exclusive_node_sizes':sorted(e.sp.size(q)for q in exclusive)},'decision':'Generic normalized constructor alone costs more new source DAG nodes than the old rho8 formula has exclusive closed nodes. K/S emission and all 8-based Q/R/E constructors remain extra. No complete rewrite/allocation justified by this local measurement.','scope':'Exact macro CFG and bounded arithmetic checks with structural source-node counts; no global optimum lower bound and no physical-state prediction.'}
(OUT/'generic-I-result.json').write_text(json.dumps(report,indent=2)+'\n');(OUT/'generic-I-sites.json').write_bytes(e.s.compact(e.s.sites(generic)));print(json.dumps(report,indent=2))