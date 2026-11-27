"""Read-only cost decomposition of completed Q218 and the sound m8 source."""
from pathlib import Path
from collections import defaultdict
import json,sys,hashlib
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H));import price_adjunction as base
b=base.b

def allnodes(t):
 out=set()
 def walk(n):
  if n in out:return
  out.add(n)
  if not b.s.leaf(n):walk(n[0]);walk(n[1])
 walk(t);return out

def profile(path,regions):
 tree=b.s.tree(json.loads(path.read_text()));contexts=defaultdict(set)
 def walk(n,start=0):
  end=start+b.sp.size(n);zone=next((name for name,lo,hi in regions if lo<=start and end<=hi),'cross-region')
  contexts[n].add(zone)
  if not b.s.leaf(n):walk(n[0],start);walk(n[1],start+b.sp.size(n[0]))
 walk(tree);original=allnodes(b.pa.tree)
 rows={}
 for name,lo,hi in regions:
  nodes={n for n,cs in contexts.items()if name in cs};exclusive={n for n,cs in contexts.items()if cs=={name}}
  rows[name]={'instructions':hi-lo,'distinct_nodes_contained':len(nodes),'exclusive_nodes':len(exclusive),'exclusive_internal_nodes':sum(not b.s.leaf(n)for n in exclusive),'contained_nodes_in_original_backend':len(nodes&original),'contained_nodes_new_to_backend':len(nodes-original)}
 return tree,{'source':str(path),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'metrics':b.s.metrics(tree),'regions':rows,'cross_region_only_nodes':sum(cs=={'cross-region'}for cs in contexts.values())}
q,qp=profile(H/'q-full218/source.sites.json',[('pre-h5',0,1677),('h5',1677,1908),('h6',1908,2258),('sym',2258,2449),('guard-bundle',2449,4548),('suffix',4548,4702)])
m,mp=profile(H/'m8-mutual-original-point-refined.sites.json',[('pre-h5',0,1677),('h5',1677,2017),('h6',2017,2367),('guard-bundle',2367,4466),('suffix',4466,4620)])
qn=allnodes(q);mn=allnodes(m);inc=('CI',1);four=((inc,inc),(inc,inc));neg=(b.pa.mac['I'][1],(four,four));ng=allnodes(neg);oldneg=allnodes((b.pa.mac['F'],b.pa.mac['I']))
r={'status':'READ_ONLY_COST_DECOMPOSITION','q218':qp,'m8':mp,'comparison':{'common_nodes':len(qn&mn),'q218_only_nodes':len(qn-mn),'m8_only_nodes':len(mn-qn),'net_DAG_change':len(mn)-len(qn),'instruction_change':4620-4702,'physical_state_change':221-218},'unary_negation':{'macro_nodes':len(ng),'macro_nodes_already_in_Q218':len(ng&qn),'macro_nodes_new_to_Q218':len(ng-qn),'old_F_I_nodes':len(oldneg),'old_F_I_nodes_already_in_Q218':len(oldneg&qn),'state_results':{'q218_variant':221,'m8_variant':225}},'scope':'Unique source subtree counts, not an additive state-cost or a lower bound. Internal nodes may be shared across regions; allocation remains separately measured.'}
(H/'q218-m8-sharing-audit.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
