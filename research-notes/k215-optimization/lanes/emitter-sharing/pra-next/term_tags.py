from pathlib import Path
import sys,json,time,hashlib,math,itertools,functools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent;sys.path[:0]=[str(L/'pra-runtime')]
import pra_pa_driver as p
s,sp,e=p.s,p.sp,p.e
parent=L/'pra-machine/pra-equation-tag2.sites.json';raw=parent.read_bytes();assert hashlib.sha256(raw).hexdigest()=='8e5ba4b8cdc859fe62a173dfe7f0e36e2926ed17986e7e6b3bb3619a683e5118';base=s.tree(json.loads(raw));oldrows=s.sites(base);og=s.graph_intervals(oldrows)
oldmac=dict(p.mac);oldmac['E']=oldmac['R'];mac=dict(oldmac);mac['P'],mac['R']=oldmac['R'],oldmac['P'];tokens=[t for _,f in p.axioms for t in p.tokens(f)]
pair=lambda a,b:(a+b)*(a+b+1)//2+b
def unpair(n):
 k=(math.isqrt(8*n+1)-1)//2;b=n-k*(k+1)//2;return k-b,b
@functools.lru_cache(None)
def term(n):
 if n==0 or n%4==1:return n
 a,b=unpair(n//4);tag=n%4;return 4*pair(term(a),term(b))+({2:3,3:2}.get(tag,tag))
@functools.lru_cache(None)
def form(n):
 if n==0 or n%4 not in(0,2):return n
 a,b=unpair(n//4)
 return 4*pair(term(a),term(b))+2 if n%4==2 else 4*pair(form(a),form(b))
def enc(t,env,new):
 if isinstance(t,str):return int(t)if t.isdigit()else env[t]
 op,a,b=t;a,b=enc(a,env,new),enc(b,env,new);tag={'C':0,'I':0,'E':2,'P':2 if new else 3,'R':3 if new else 2}[op];return 4*pair(a,b)+tag
for n in range(4096):assert term(term(n))==n and form(form(n))==n
checks=0
for vals in itertools.product(range(3),repeat=3):
 a=dict(zip('abc',vals));b={k:term(v)for k,v in a.items()}
 for name,f in p.axioms:assert form(enc(f,a,False))==enc(f,b,True),(name,vals);checks+=1
assert term(0)==0 and term(1)==1 and term(5)==5 and term(9)==9
assert form(2)==2 and form(10)==10 and form(268)==268
results=[]
for name,mm in [('identity',oldmac),('swap-P-It',mac)]:
 start=time.monotonic();emitter=p.balance([mm[t]for t in tokens]);initial=sp.apply_closed_splices(base,{(99,4006):emitter});delta=sp.size(emitter)-(4006-99);e.mac=mm
 new=p.optimize(initial,99,99+sp.size(emitter),tokens,width=1,zero_bound=6);rows=s.sites(new);g=s.graph_intervals(rows);assert g==s.graph_arithmetic(rows)[0] and g==s.graph_intervals(s.sites(initial));assert e.flat(new)==e.flat(base)[:99]+e.flat(emitter)+e.flat(base)[4006:]
 def pos(i):
  if 99<=i<4006:assert i==99;return 99
  return i if i<99 else i+delta
 for i in list(range(99))+list(range(4006,len(oldrows))):assert rows[pos(i)][1:]==oldrows[i][1:]and g[pos(i)]==[og[i][0],[pos(j)for j in og[i][1]]]
 assert rows[:99]==oldrows[:99]
 out=s.compact(rows);dest=H/(name+'.sites.json');dest.write_bytes(out);bad=[i for i,(path,op,arg)in enumerate(rows)if op=='CI'and arg==1 and path.endswith('000000')]
 r={'name':name,'source':str(dest),'source_sha256':hashlib.sha256(out).hexdigest(),'metrics':s.metrics(new),'raw_metrics':s.metrics(initial),'primitive_delta':delta,'CI1_bad':bad,'exact_word_and_CFG':True,'prefix0_to99_exact':True,'seconds':time.monotonic()-start};results.append(r);print(json.dumps(r),flush=True)
(H/'term-tags-result.json').write_text(json.dumps({'status':'TERM_TAG_INVOLUTION_AND_SOURCE_PRICE','original_dag':227,'term_formula_involution_cases':4096,'axiom_recode_instances':checks,'fixed_constants':[0,1,5,9],'fixed_seed_target_bridge':[2,10,268],'term_tags_old':{'C':0,'P':3,'It':2},'term_tags_new':{'C':0,'P':2,'It':3},'formula_tags_unchanged':True,'results':results,'allocated':False},indent=2)+'\n')

