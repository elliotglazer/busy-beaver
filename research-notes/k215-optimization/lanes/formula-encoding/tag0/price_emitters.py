"""Emitter-only price. Deliberately NOT a valid machine: zero-default checker is unchanged."""
from pathlib import Path
import json,sys,hashlib
HERE=Path(__file__).parent;sys.path.insert(0,str(HERE.parent/'pa196-backend'))
import baseline as e

def main():
 base=HERE.parent/'pa196-backend/pa-round2-0-0-h5swap.json';tree=e.s.tree(json.loads(base.read_text()));tokens=e.tokenize(tree,50,131)+e.tokenize(tree,145,224)+e.tokenize(tree,291,4209)
 change={'I':e.mac['R'],'R':e.mac['I'],'F':e.mac['Z']};edits={};counts={}
 for k,lo,hi in tokens:
  if k in change:edits[lo,hi]=change[k];counts[k]=counts.get(k,0)+1
 # readDCons includes the final outer implication arithmetic; append its new tag.
 block=e.sp.serial(e.sp.closed_forest(tree,224,291));edits[224,291]=(block,('CI',1));counts['I_readDCons']=1
 new=e.sp.apply_closed_splices(tree,edits);rows=e.s.sites(new);raw=e.s.compact(rows)
 (HERE/'emitter-only-invalid-source.json').write_bytes(raw)
 lengths={rg:e.sp.size(q)for rg,q in edits.items()}
 def mapped(i):return i+sum(n-hi+lo for(lo,hi),n in lengths.items()if hi<=i)
 def target(i):
  for lo,hi in edits:
   if lo<=i<hi:assert i==lo;return mapped(i)
  return mapped(i)
 old=e.s.graph_intervals(e.s.sites(tree));g=e.s.graph_intervals(rows);bound=0
 for i,(ef,ds)in enumerate(old):
  if any(lo<=i<hi for lo,hi in edits):continue
  assert g[mapped(i)]==[ef,[target(d)for d in ds]],i;bound+=1
 # Reparse the ordinary formula forest under NEW macros; phi ASTs stay identical.
 macros=dict(e.mac);macros.update(change);macros['F']=e.mac['Z']
 patterns=sorted([(e.flat(v),k)for k,v in macros.items()if k not in('Z','La','Lb','Lc','+')],key=lambda x:-len(x[0]))
 def parsed(t,lo,hi):
  word=e.flat(t);at=lo;st=[]
  while at<hi:
   for w,k in patterns:
    if at+len(w)<=hi and word[at:at+len(w)]==w:break
   else:raise ValueError(('unparsed',at,word[at]))
   if k in('a','b','c','F'):st.append(k)
   else:
    r=st.pop();l=st.pop();st.append((k,r,l)if k=='Q'else(k,l,r))
   at+=len(w)
  return st
 expected=[x[0]for x in e.parse(tree,503,4209)[0]];assert parsed(new,mapped(503),mapped(4209))==expected
 result={'status':'EMITTER_ONLY_NOT_A_VALID_MACHINE','counts':counts,'old_metrics':e.s.metrics(tree),'new_metrics':e.s.metrics(new),'source_sha256':hashlib.sha256(raw).hexdigest(),'outside_instructions_bound':bound,'formula_forest_preserved_under_new_tags':True,'required_missing_changes':['halt target0 replaces1','MP compares4*pair+1','all failed-command/cached-theorem defaults must become valid theorem1','empty stack decoding must never manufacture false0','initial theorem/cache registers must be1','positive stack representation or explicit empty-stack handling required'],'scope':'Literal source DAG cost of formula emission only; no full checker or runtime claim.'}
 (HERE/'emitter-only-price.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
