import json,sys,hashlib
from functools import cache
from pathlib import Path
import encoding_experiment as e
s,sp=e.s,e.sp
@cache
def nodes(t):return frozenset([t]) if s.leaf(t) else nodes(t[0])|nodes(t[1])|{t}
base_nodes=nodes(e.tree)
flat_templates={}
for t in base_nodes:
 if s.boundary(t)==(0,0,False):flat_templates.setdefault(e.flat(t),[]).append(t)
def score(t):return len(nodes(t)-base_nodes),s.metrics(t)['maximum_zero_run'],s.metrics(t)['maximum_depth']
@cache
def form_word(f):return tuple(z for k in e.postfix(f) for z in e.flat(e.mac[k]))
@cache
def emit(f):
 if isinstance(f,str):return e.mac[f]
 word=form_word(f)
 if word in flat_templates:return min(flat_templates[word],key=score)
 a,b=emit(f[1]),emit(f[2]);op=e.mac[f[0]]
 candidates=[(a,(b,op)),((a,b),op)]
 return min(candidates,key=score)
def make(f,name):
 new=sp.apply_closed_splices(e.tree,{(2885,4482):emit(f)})
 rr=s.sites(new);assert s.graph_arithmetic(rr)[0]==s.graph_intervals(rr)
 path=e.ROOT/name;path.mkdir(exist_ok=True);(path/'sites.json').write_bytes(s.compact(rr))
 result={'scope':'Source re-emission and numeric AST; no runtime/calibration proof','baseline':s.metrics(e.tree),'metrics':s.metrics(new),'source_sha256':hashlib.sha256(s.compact(rr)).hexdigest(),'nks_ast':f}
 (path/'source-result.json').write_text(json.dumps(result,indent=2)+'\n');print(name,result['metrics']);return path
if __name__=='__main__':
 old=make(e.nks('a','b','c'),'baseline-reemit')
 new=make(e.nks_minus('a','b','c'),'nks-minus-reemit')
