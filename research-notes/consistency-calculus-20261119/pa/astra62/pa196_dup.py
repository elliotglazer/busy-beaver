from pathlib import Path
import sys,json,itertools,hashlib,random
here=Path(__file__).resolve().parent;sys.path.insert(0,str(here.parent))
from return_pop_probe import e,verify
from frozen_context_compile import compile_source
from remove_success_push import encode
sp=e.sp
def loop(x,*actions):
 return (("CD",x),(sp.serial(list(actions)),("CC",2)))
def inc(x):return ("CI",x)
def copy(src,dst,tmp):return (loop(src,inc(dst),inc(tmp)),loop(tmp,inc(src)))
def dup_general(n=6,w=7,rev=False):
 return sp.serial([copy(2,n,w),copy(1,n,w),loop(n,inc(2),loop(n,inc(2),inc(w)),loop(w,inc(n)))][::1]) if not rev else sp.serial([copy(1,n,w),copy(2,n,w),loop(n,inc(2),loop(n,inc(w),inc(2)),loop(w,inc(n)))])
tokens=e.tokenize(e.tree,2258,2746)
print(tokens[:22])
def test_macro(t):
 # Install sentinel edges after the macro; use the arithmetic compiler to verify closed normalized effects.
 local=e.sp.sites((t,("CI",0)));g=e.sp.cfg_intervals(local);end=len(local)-1
 for x,s in itertools.product(range(13),range(9)):
  rs=[11,x,s,4,5,6,0,0,17];pc=0
  for ticks in range(25000):
   if pc==end:break
   ins=g[pc]; op=ins[0]
   if op=="CI":rs[ins[1]]+=1;pc=ins[2][0]
   elif op=="CD":
    if rs[ins[1]]:rs[ins[1]]-=1;pc=ins[2][1]
    else:pc=ins[2][0]
   else:pc=ins[2][0]
  else:raise RuntimeError((x,s))
  assert rs==[11,x,(x+s)*(x+s+1)//2+s,4,5,6,0,0,17],(x,s,rs)
def run():
 results=[];best=None
 for n,w in [(6,7),(7,6)]:
  for rev in (0,1):
   d=dup_general(n,w,rev)
   test_macro(d)
   for name,interval in [("eq",[(2340,2422)]),("mem",[(2584,2664)]),("both",[(2340,2422),(2584,2664)])]:
    try:
     t=sp.apply_closed_splices(e.tree,{cut:d for cut in interval});sites=sp.sites(t);met=sp.metrics(t)
     assert sp.cfg_intervals(sites)==sp.cfg_arithmetic(sites)
     T=compile_source(t);score=len(T)//2
     results.append([name,n,rev,len(sites),met["dag_nodes"],met["maximum_zero_run"],score])
     if best is None or score<best[0]:best=score,t,T,results[-1]
    except (ValueError,AssertionError) as ex:results.append([name,n,rev,str(ex)[:160]])
 print(results,flush=True)
 if best:
  score,t,T,rec=best;sites=sp.sites(t);binary=encode(T)
  (here/"pa196-dup-best.tm").write_bytes(binary);(here/"pa196-dup-best.sites.json").write_bytes(sp.compact(sites))
  receipt={"results":results,"best":rec,"sha256":hashlib.sha256(binary).hexdigest(),"macro_cases":117}
 else:receipt={"results":results}
 (here/"pa196-dup.json").write_text(json.dumps(receipt,indent=2)+"\n")
if __name__=="__main__":run()

