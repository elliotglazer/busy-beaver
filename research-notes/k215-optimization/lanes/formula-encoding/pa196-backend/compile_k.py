import json,time,hashlib
from pathlib import Path
import baseline as e
from pa_word_dp import optimize
s,sp=e.s,e.sp
I,R,Q,N=e.I,e.R,e.Q,e.Nn

def reqsafe(b,k,m):return Q(b,I(Q(b,I(R(k,b),m)),m))
def sub(a,b,k):return Q(k,I(R(a,k),R(b,k)))
def close_safe(a,b,k,m):return Q(b,I(R(k,b),N(Q(a,I(Q(a,I(sub(a,b,k),reqsafe(b,k,m))),m)))))
def safe(a,b,c):return Q(c,I(close_safe(a,b,c,c),N(reqsafe(b,c,c))))
def reqpositive(b,k,m):return Q(b,I(m,N(Q(b,I(m,N(R(k,b)))))))
def close_positive(a,b,k,m):return Q(b,I(R(k,b),N(Q(a,I(m,N(Q(a,I(sub(a,b,k),reqpositive(b,k,m)))))))))
def positive(a,b,c):return Q(c,I(close_positive(a,b,c,c),N(reqpositive(b,c,c))))

def flip_h5(t):return sp.apply_closed_splices(t,{(1677,1703):e.mac['b'],(1703,1729):e.mac['a']})

def outside_binding(new,newlen):
 # Three exact edited spans, including the two exchanged copy macros.
 edits=[(1677,1703,26),(1703,1729,26),(2746,3557,newlen)]
 oldg=s.graph_intervals(e.rows);ng=s.graph_intervals(s.sites(new))
 def mapped(i):return i+sum(n-hi+lo for lo,hi,n in edits if hi<=i)
 def target(i):
  for lo,hi,n in edits:
   if lo<=i<hi:
    assert i==lo,('outside entry into edit',i,lo,hi)
    return mapped(lo)
  return mapped(i)
 count=0
 for i,(ef,ds) in enumerate(oldg):
  if any(lo<=i<hi for lo,hi,n in edits):continue
  assert ng[mapped(i)]==[ef,[target(d) for d in ds]],i
  count+=1
 return count

def main():
 reports=[];inputs=[]
 for name,f in [('safe-negative',safe('a','b','c')),('positive',positive('a','b','c'))]:
  inputs.append({'name':name,'ast':f,'tokens':e.postfix(f),'qgate_span':[2746,3557],'head5_swap_spans':[[1677,1703],[1703,1729]],'baseline':'PA196 pinned407cdc356f6b586635e71ac92be394255f4bfea4','Q_encoding':'body-first','R_orientation':'container-first; transposed at every K membership occurrence'})
 (e.HERE/'k-core-tokens.json').write_text(json.dumps(inputs,indent=2)+'\n')
 for name,f in [('safe-negative',safe('a','b','c')),('positive',positive('a','b','c'))]:
  start=time.monotonic();t=flip_h5(e.tree);tokens=e.postfix(f)
  first=tokens[0];tokens=('Z','L'+first)+tokens[1:] if first in ('a','b','c') else tokens
  t=optimize(t,2746,3557,tokens,width=2)
  rows=s.sites(t);length=sum(len(e.flat(e.mac[x])) for x in e.postfix(f));delta=length-811
  actual,_=e.parse(t,2746,3557+delta);assert len(actual)==1 and actual[0][0]==f
  h5,_=e.parse(t,1677,1908);want=N(Q('b',N(e.E('b','a'))));assert h5[0][0]==want and len(h5)==1
  count=outside_binding(t,length);raw=s.compact(rows);report={'name':name,'metrics':s.metrics(t),'new_core_primitives':length,'outside_instructions_bound':count,'new_h5':want,'sha256':hashlib.sha256(raw).hexdigest(),'seconds':time.monotonic()-start,'scope':'Exact source AST transformation and outside CFG binding. K logical calibration and new physical allocation/runtime not proved by this script.'};reports.append(report)
  (e.HERE/('pa-k-'+name+'.json')).write_bytes(raw);print(json.dumps(report),flush=True)
 (e.HERE/'compile-k-result.json').write_text(json.dumps(reports,indent=2)+'\n')
if __name__=='__main__':main()
