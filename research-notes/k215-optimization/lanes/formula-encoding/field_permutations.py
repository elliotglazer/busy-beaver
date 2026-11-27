import json,itertools,hashlib
import encoding_experiment as e
s,sp=e.s,e.sp

def tokens_for(t,lo,hi):
 word=e.flat(t);at=lo;out=[]
 while at<hi:
  for w,k in e.patterns:
   if at+len(w)<=hi and word[at:at+len(w)]==w:out.append((k,at,at+len(w)));at+=len(w);break
  else:raise ValueError(('No output macro',at))
 return out

def annotated(lo,hi,initial=False,t=None):
 st=[('$',lo,lo)] if initial else [];nodes=[]
 for k,a,z in (e.tokenize(lo,hi) if t is None else tokens_for(t,lo,hi)):
  if k in ['a','b','c','F','Z']:node=k;start=a;children=None
  else:
   right,rl,rh=st.pop();left,ll,lh=st.pop();node=(k,left,right);start=ll;children=((ll,lh),(rl,rh));nodes.append((node,start,z,a,children))
  st.append((node,start,z))
 return st,nodes
forest,nodes=annotated(214,4556,True)
_,gen=annotated(26,107)
allnodes=nodes+gen

def reverse_fields(kinds):
 t=e.tree
 for node,start,z,a,children in sorted(allnodes,key=lambda v:v[2]-v[1]):
  if node[0] not in kinds:continue
  (ll,lh),(rl,rh)=children
  assert lh==rl and '$' not in e.postfix(node)
  left=sp.serial(sp.closed_forest(t,ll,lh));right=sp.serial(sp.closed_forest(t,rl,rh))
  t=sp.apply_closed_splices(t,{(ll,lh):right,(rl,rh):left})
 return t

def swap_q_e_tags():
 edits={}
 for node,start,z,a,children in allnodes:
  if node[0]=='Q':edits[a,z]=e.mac['E']
  if node[0]=='E':edits[a,z]=e.mac['Q']
 return sp.apply_closed_splices(e.tree,edits)

def transformed(f,kinds):
 if isinstance(f,str):return f
 a,b=transformed(f[1],kinds),transformed(f[2],kinds)
 return (f[0],b,a) if f[0] in kinds else (f[0],a,b)

def main():
 results=[]
 for kinds in [('Q',),('R',),('E',),('Q','R'),('Q','E'),('R','E'),('Q','R','E')]:
  name='reverse-'+''.join(kinds)
  try:
   t=reverse_fields(kinds);rr=s.sites(t);assert s.graph_arithmetic(rr)[0]==s.graph_intervals(rr)
   got,_=annotated(214,4556,True,t)
   assert [f for f,_,_ in got]==[transformed(f,kinds) for f,_,_ in forest]
   gotgen,_=annotated(26,107,False,t);oldgen,_=annotated(26,107)
   assert [f for f,_,_ in gotgen]==[transformed(f,kinds) for f,_,_ in oldgen]
  except (AssertionError,ValueError) as ex:results.append({'name':name,'error':repr(ex)});continue
  result={'name':name,'metrics':s.metrics(t),'independent_symbolic_macro_reparse':True,'scope':'Source-level field reversal only. Mathematical numeric-calculus calibration and physical allocation remain.'};results.append(result)
  if result['metrics']['dag_nodes']<=215:
   (e.ROOT/(name+'.json')).write_bytes(s.compact(rr));result['sha256']=hashlib.sha256(s.compact(rr)).hexdigest()
 t=swap_q_e_tags();rr=s.sites(t);assert s.graph_arithmetic(rr)[0]==s.graph_intervals(rr);results.append({'name':'swap-Q-E-tags','metrics':s.metrics(t),'scope':'I=0,R=1 unchanged, so truth0 and falsum1 unaffected; Q/E arithmetic tags swapped in all emitters.'})
 if s.metrics(t)['dag_nodes']<=215:(e.ROOT/'swap-Q-E-tags.json').write_bytes(s.compact(rr))
 (e.ROOT/'field-permutation-result.json').write_text(json.dumps(results,indent=2)+'\n')
 print(json.dumps(results,indent=2))
if __name__=='__main__':main()
