import json,time,hashlib,gc
import encoding_experiment as e
from word_dp import optimize
from field_permutations import annotated,transformed

def revpost(f,rev):
 if isinstance(f,str):return (f,)
 a,b=f[1:]
 if f[0] in rev:a,b=b,a
 return revpost(a,rev)+revpost(b,rev)+(f[0],)

def main():
 forest,_=annotated(214,4556,True);gen,_=annotated(26,107)
 heads=[x for x in forest if '$' not in e.postfix(x[0])]+gen
 result=[]
 for name,rev in [('identity',()),('reverseQ',('Q',)),('reverseRE',('R','E'))]:
  tree=e.tree;start=time.monotonic();trace=[]
  for f,lo,hi in sorted(heads,key=lambda x:-x[1]):
   tokens=revpost(f,rev)
   first=tokens[0]
   if first in ('a','b','c'):tokens=('Z','L'+first)+tokens[1:]
   print('begin',name,lo,hi,len(tokens),flush=True)
   try:tree=optimize(tree,lo,hi,tokens,width=1)
   except (ValueError,RuntimeError) as ex:
    split={'a':('Z','La'),'b':('Z','Lb'),'c':('Z','Lc'),'F':('Z','+'),'R':('I','+'),'Q':('I','+','+'),'E':('I','+','+','+')}
    tokens=tuple(y for x in revpost(f,rev) for y in split.get(x,(x,)))
    print('fallback',name,lo,hi,len(tokens),flush=True)
    tree=optimize(tree,lo,hi,tokens,width=1)
   gc.collect();trace.append({'span':[lo,hi],'metrics':e.s.metrics(tree)})
  rows=e.s.sites(tree);assert len(rows)==4751
  newforest,_=annotated(214,4556,True,tree);newgen,_=annotated(26,107,False,tree)
  assert [f for f,_,_ in newforest]==[transformed(f,rev) for f,_,_ in forest]
  assert [f for f,_,_ in newgen]==[transformed(f,rev) for f,_,_ in gen]
  out={'name':name,'metrics':e.s.metrics(tree),'seconds':time.monotonic()-start,'trace':trace,'scope':'Symbolically checked full AX+GEN recoding and CFG; no physical runtime/calculus proof','sha256':hashlib.sha256(e.s.compact(rows)).hexdigest()};result.append(out)
  (e.ROOT/('recode-dp-'+name+'.json')).write_bytes(e.s.compact(rows));print(name,out['metrics'],out['seconds'],flush=True)
 (e.ROOT/'recode-dp-result.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
