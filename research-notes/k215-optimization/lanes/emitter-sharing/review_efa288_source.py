from pathlib import Path
import sys,json,hashlib,importlib.util,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'efa-independent-review';O.mkdir(exist_ok=True)
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
s,sp=e.s,e.sp
src=L/'efa-runtime/row-first/first-10-open-bad-fragment.sites.json';parent=L/'emitter-sharing/horn-rho-deletion/efa-readers-only-local.sites.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src)=='4ba97fe587cc2e52759f8763a62d4fa7b5b6433758e1c230d72c04a2bf11566b'
assert sha(parent)=='da2ed7466a381f0d4aeea8630b7552d0dfcd6e3c96cff11522aeabfe482823bc'
spec=importlib.util.spec_from_file_location('fixed_efa',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
assert sha(L/'efa-machine/efa-sum-formulas.json')=='9382ec822c32c5d447a709c19b94a8de19710e19d70fabc7d3b10e32f4836917'
old=s.tree(json.loads(parent.read_text()));new=s.tree(json.loads(src.read_text()));oldrows=s.sites(old);rows=s.sites(new);ow=e.flat(old);nw=e.flat(new);og=s.graph_intervals(oldrows);ng=s.graph_intervals(rows)
spans=[];at=99
for f in b.axioms:
 word=sum((e.flat(b.mac[k])for k in b.tokens(f)),());hi=at+len(word);assert ow[at:hi]==word;spans.append((at,hi));at=hi
order=[10]+list(range(10))+list(range(11,20))+[20];assert len(set(order))==21
expected=ow[:99]+sum((ow[a:z]for i in order for a,z in [spans[i]]),())+ow[at:]
assert nw==expected
frags=[q for i in order for q in sp.closed_forest(old,*spans[i])];canonical=sp.apply_closed_splices(old,{(99,at):sp.serial(frags)})
assert ng==s.graph_intervals(s.sites(canonical))==s.graph_arithmetic(rows)[0]
assert nw[:99]==ow[:99]and nw[at:]==ow[at:]
for i in list(range(99))+list(range(at,len(rows))):assert ng[i]==og[i],i
for i in range(71,99):assert ng[i]==og[i]
m=s.metrics(new);assert m=={'dag_nodes':288,'leaf_occurrences':7099,'maximum_depth':38,'maximum_zero_run':6}
assert not[i for i,(p,o,a)in enumerate(rows)if o=='CI'and a==1 and p.endswith('000000')]
# Re-evaluate exact symbolic native command algebra with an independently enumerated stack.
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
horn=order[:-1];w.heads=lambda D,H,c,d,h:[w.Code('head',(i,D,H,c))for i in reversed(horn)]+[2]
w.gate=lambda c,D,H:0 if c==D or c==H else 7324 if all(isinstance(v,int)for v in(c,D,H))else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*23;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*21+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*22+[w.MP(0)]
t,st,d,h,z,D,Hh,c,v=[w.var(x)for x in ['t','st','d','h','z','D','H','c','v']]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
inverse={i:len(horn)-horn.index(i)for i in range(20)}
assert inverse=={**{i:19-i for i in range(10)},10:20,**{i:20-i for i in range(11,20)}}
for i,j in inverse.items():
 cmd=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(21-j)
 assert w.run(cmd,(t,st,0,0))==(w.Code('head',(i,D,Hh,c)),st,0,0)
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(22),(t,st,0,0))==(7324,st,0,0)
for ant in [0,1,w.var('A>=2',True)]:
 cmd=[w.SHIFT,w.SHIFT,w.MP(v),w.AX(v,0,0)]+[w.SHIFT]*23
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,v),st)),0,0))==(None if ant==1 else(v,st,0,0))
report={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_INDEPENDENT_EFA_REORDERED_SOURCE_REVIEW','source_sha256':sha(src),'parent_sha256':sha(parent),'metrics':m,'unchanged_schema_count':20,'row_order_zero_based':order,'guarded_bridge_code':7324,'bridge_still_last':True,'inverse_selectors':inverse,'command_checks':27,'stack_heads':21,'exact_whole_word':True,'exact_both_CFGs':True,'unchanged_prefix_and_guard_rows':99+len(rows)-at,'exact_readers_including_exit_rows':28,'read_cache_effect':'Inherited exact28-row reader contracts: proof fields consumed in same order; only D,H update; top/stack/selector preserved, scratch6/7 restored.','scope':'Independent source/word/CFG/command check only. Table and startup reviewed separately when package ready.'}
(O/'source-review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
