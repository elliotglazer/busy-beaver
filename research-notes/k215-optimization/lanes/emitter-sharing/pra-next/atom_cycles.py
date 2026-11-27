from pathlib import Path
import sys,json,time,hashlib,math,functools,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent;sys.path.insert(0,str(L/'pra-runtime'))
import pra_pa_driver as p
s,sp,e=p.s,p.sp,p.e
parent=H/'delete-right-id.sites.json';raw=parent.read_bytes();assert hashlib.sha256(raw).hexdigest()=='137aec9b167244ff49298a87be55f5e5f115499837346fa52f358cdf3c69c388'
base=s.tree(json.loads(raw));oldrows=s.sites(base);og=s.graph_intervals(oldrows);mac=dict(p.mac);mac['E']=mac['R'];axes=[row for i,row in enumerate(p.axioms)if i!=1]
pair=lambda a,b:(a+b)*(a+b+1)//2+b

def unpair(n):
 k=(math.isqrt(8*n+1)-1)//2;b=n-k*(k+1)//2;return k-b,b

def enc(t,env):
 if isinstance(t,str):return int(t)if t.isdigit()else env[t]
 op,a,b=t;return 4*pair(enc(a,env),enc(b,env))+{'C':0,'I':0,'E':2,'P':3,'R':2}[op]

def run(name,mapping):
 started=time.monotonic();swap={str(x):str(y)for x,y in mapping.items()};inverse={y:x for x,y in mapping.items()}
 def ren(t):return swap.get(t,t)if isinstance(t,str)else[t[0],ren(t[1]),ren(t[2])]
 newaxes=[[n,ren(f)]for n,f in axes[:-1]]+[[axes[-1][0],['I',ren(axes[-1][1][1]),'1']]]
 @functools.lru_cache(None)
 def term(n):
  if n==0:return 0
  if n%4==1:return mapping.get(n,n)
  a,b=unpair(n//4);return 4*pair(term(a),term(b))+n%4
 @functools.lru_cache(None)
 def form(n):
  if n==0 or n%4 not in(0,2):return n
  a,b=unpair(n//4);return 4*pair(term(a),term(b))+2 if n%4==2 else 4*pair(form(a),form(b))
 @functools.lru_cache(None)
 def iterm(n):
  if n==0:return 0
  if n%4==1:return inverse.get(n,n)
  a,b=unpair(n//4);return 4*pair(iterm(a),iterm(b))+n%4
 @functools.lru_cache(None)
 def iform(n):
  if n==0 or n%4 not in(0,2):return n
  a,b=unpair(n//4);return 4*pair(iterm(a),iterm(b))+2 if n%4==2 else 4*pair(iform(a),iform(b))
 for n in range(4096):assert iterm(term(n))==n and iform(form(n))==n
 checks=0
 for vals in itertools.product(range(3),repeat=3):
  env=dict(zip('abc',vals));nenv={k:term(v)for k,v in env.items()}
  for (n,f),(nn,nf)in zip(axes,newaxes):assert n==nn and form(enc(f,env))==enc(nf,nenv);checks+=1
 assert form(1)==1 and form(2)==2
 tokens=[t for _,f in newaxes for t in p.tokens(f)];emitter=p.balance([mac[t]for t in tokens]);initial=sp.apply_closed_splices(base,{(99,3816):emitter});delta=sp.size(emitter)-(3816-99);e.mac=mac
 out=p.optimize(initial,99,99+sp.size(emitter),tokens,width=1,zero_bound=6);rows=s.sites(out);g=s.graph_intervals(rows)
 assert g==s.graph_arithmetic(rows)[0]==s.graph_intervals(s.sites(initial))
 assert e.flat(out)==e.flat(base)[:99]+e.flat(emitter)+e.flat(base)[3816:]
 def pos(i):return i if i<99 else 99 if i==99 else i+delta
 for i in list(range(99))+list(range(3816,len(oldrows))):assert rows[pos(i)][1:]==oldrows[i][1:]and g[pos(i)]==[og[i][0],[pos(j)for j in og[i][1]]]
 assert rows[:99]==oldrows[:99]
 raw=s.compact(rows);dest=H/(name+'.sites.json');dest.write_bytes(raw)
 result={'name':name,'atom_permutation':mapping,'source_sha256':hashlib.sha256(raw).hexdigest(),'source':str(dest),'metrics':s.metrics(out),'primitive_delta':delta,'inverse_roundtrip_cases':4096,'schema_recoding_cases':checks,'target':form(10),'bridge':form(268),'dummy':2,'halt_target':1,'exact_word_and_CFG':True,'axioms':newaxes,'seconds':time.monotonic()-started,'allocated':False}
 (H/(name+'-result.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items()if k!='axioms'}),flush=True)
 return result
if __name__=='__main__':
 results=[run('cycle-S-L-R',{1:5,5:9,9:1}),run('cycle-S-R-L',{1:9,9:5,5:1})]
 (H/'atom-cycles-result.json').write_text(json.dumps(results,indent=2)+'\n')
