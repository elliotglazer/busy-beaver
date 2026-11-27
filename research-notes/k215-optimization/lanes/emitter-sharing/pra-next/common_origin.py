from pathlib import Path
import sys,json,time,hashlib,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1];sys.path.insert(0,str(L/'pra-runtime'))
import pra_pa_driver as p
s,sp,e=p.s,p.sp,p.e
parent=H/'swap-S-L.sites.json';assert hashlib.sha256(parent.read_bytes()).hexdigest()=='6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c'
base=s.tree(json.loads(parent.read_text()));oldrows=s.sites(base);og=s.graph_intervals(oldrows);mac=dict(p.mac);mac['E']=mac['R'];axes=json.loads((H/'swap-S-L-result.json').read_text())['axioms']
assert axes[6][0]=='common_origin'
def renamed(x,m):return m.get(x,x)if isinstance(x,str)else[x[0],renamed(x[1],m),renamed(x[2],m)]
for name,perm in [('common-origin-abc',{'a':'b','b':'c','c':'a'}),('common-origin-acb',{'a':'c','b':'b','c':'a'})]:
 start=time.monotonic();inverse={v:k for k,v in perm.items()};newaxes=json.loads(json.dumps(axes));newaxes[6][1]=renamed(axes[6][1],perm);assert renamed(newaxes[6][1],inverse)==axes[6][1]
 tokens=[t for _,f in newaxes for t in p.tokens(f)];emitter=p.balance([mac[t]for t in tokens]);initial=sp.apply_closed_splices(base,{(99,3800):emitter});delta=sp.size(emitter)-(3800-99);e.mac=mac
 out=p.optimize(initial,99,99+sp.size(emitter),tokens,width=1,zero_bound=6);rows=s.sites(out);g=s.graph_intervals(rows)
 assert g==s.graph_arithmetic(rows)[0]==s.graph_intervals(s.sites(initial));assert e.flat(out)==e.flat(base)[:99]+e.flat(emitter)+e.flat(base)[3800:]
 def pos(i):return i if i<99 else 99 if i==99 else i+delta
 for i in list(range(99))+list(range(3800,len(oldrows))):assert rows[pos(i)][1:]==oldrows[i][1:]and g[pos(i)]==[og[i][0],[pos(j)for j in og[i][1]]]
 raw=s.compact(rows);dest=H/(name+'.sites.json');dest.write_bytes(raw)
 r={'name':name,'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':s.metrics(out),'primitive_delta':delta,'schema_parameter_permutation':perm,'changed_schema':'common_origin','unchanged_other_schemas':True,'inverse_AST_check':True,'exact_word_and_CFG':True,'axioms':newaxes,'seconds':time.monotonic()-start,'allocated':False}
 (H/(name+'-result.json')).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k!='axioms'}),flush=True)
