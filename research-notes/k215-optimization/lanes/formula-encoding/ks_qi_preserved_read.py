import json,time,hashlib
from pathlib import Path
import encoding_experiment as e
from word_dp import optimize
from field_permutations import annotated
s,sp=e.s,e.sp
K=e.I('a',e.I('b','a'))
S=e.I(e.I('a',e.I('b','c')),e.I(e.I('a','b'),e.I('a','c')))
QI=e.I(e.Q('a','b'),e.Q('a',e.Q('a','b')))
V=e.I(e.R('a','b'),e.Q('c',e.R('a','b')))
readB=sp.serial(sp.closed_forest(e.tree,159,173));readA=sp.serial(sp.closed_forest(e.tree,200,214))
e.mac.update(readB=readB,readA=readA,noop=(('CD',6),('CI',6)))
KSwords=('noop','readB','noop','readA')+e.postfix(K)+e.postfix(S)

def outside_binding(new,ks_len,bundle_len):
 oldg=s.graph_intervals(e.rows);newg=s.graph_intervals(s.sites(new))
 edits=[(107,479,ks_len),(2643,4556,bundle_len)]
 def mapped(i):return i+sum(n-(hi-lo) for lo,hi,n in edits if hi<=i)
 def target(i):
  for lo,hi,n in edits:
   if lo<=i<hi:
    assert i==lo,('outside jump enters macro interior',i,lo,hi)
    return mapped(lo)
  return mapped(i)
 count=0
 for i,(effect,tos) in enumerate(oldg):
  if any(lo<=i<hi for lo,hi,n in edits):continue
  assert newg[mapped(i)]==[effect,[target(t) for t in tos]],(i,newg[mapped(i)],effect,tos)
  count+=1
 return count

def main():
 receipt=[];tokens=[]
 for name,nks in [('oldK',e.nks('a','b','c')),('negativeSafe',e.nks_variant('a','b','c',True,True))]:
  bundle=e.N(e.I(QI,e.I(V,nks)))
  token={'name':name,'ks':KSwords,'K':K,'S':S,'QI':QI,'bundle':bundle,'bundle_tokens':e.postfix(bundle),'source_ranges':[[107,479],[2643,4556]]};tokens.append(token)
 (e.ROOT/'ks-qi-preserved-read-tokens.json').write_text(json.dumps(tokens,indent=2)+'\n')
 for token in tokens:
  name=token['name'];start=time.monotonic();print('begin',name,flush=True)
  bundle=token['bundle'];bt=e.postfix(bundle)
  # Expose the first push/load boundary; original context needs this freedom.
  first=bt[0];bt=('Z','L'+first)+bt[1:] if first in ('a','b','c') else bt
  t=optimize(e.tree,2643,4556,bt,width=1)
  t=sp.apply_closed_splices(t,{(107,159):e.mac['noop'],(173,200):e.mac['noop']})
  t=optimize(t,139,404,e.postfix(K)+e.postfix(S),width=2)
  rows=s.sites(t);kslen=sum(len(e.flat(e.mac[x])) for x in KSwords);blen=sum(len(e.flat(e.mac[x])) for x in e.postfix(bundle));delta=kslen-372
  assert len(rows)==4751+delta+blen-1913
  got,_=annotated(139,107+kslen,False,t)
  assert [f for f,_,_ in got]==[K,S],got
  got,_=annotated(2643+delta,2643+delta+blen,False,t)
  # JSON arrays were roundtripped only in memory; exact tuple AST expected.
  assert len(got)==1 and got[0][0]==bundle,(got,bundle)
  assert e.flat(t)[:107]==e.flat(e.tree)[:107]
  assert e.flat(t)[2643+delta+blen:]==e.flat(e.tree)[4556:]
  bound=outside_binding(t,kslen,blen)
  raw=s.compact(rows);out={'name':name,'metrics':s.metrics(t),'ks_len':kslen,'bundle_len':blen,'outside_instructions_bound':bound,'seconds':time.monotonic()-start,'sha256':hashlib.sha256(raw).hexdigest(),'scope':'Exact K/S and gated QI source AST, fixed input-read order, unchanged outside CFG. Logic calibration referenced separately; no physical runtime proof.'}
  receipt.append(out);(e.ROOT/('ks-qi-preserved-read-'+name+'.json')).write_bytes(raw)
  print(json.dumps(out),flush=True)
 (e.ROOT/'ks-qi-preserved-read-result.json').write_text(json.dumps(receipt,indent=2)+'\n')
if __name__=='__main__':main()
