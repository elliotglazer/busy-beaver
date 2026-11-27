from pathlib import Path
import json,hashlib,time
import price as p
from compile_k import reqsafe,close_safe,safe
E=p.e;I,R,Q,N=E.I,E.R,E.Q,E.Nn

def local(b,c,m):return I(Q(b,I(R(c,b),m)),m)
def proposed(a,b,c):return Q(c,I(close_safe(a,b,c,c),N(local(b,c,c))))
def main():
  start=time.monotonic();reports=[]
  for base in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
    tree=E.s.tree(json.loads((p.PA/base).read_text()));g=E.s.graph_intervals(E.s.sites(tree));_,nodes=E.parse(tree,2746,4108)
    hits=[(lo,hi)for f,lo,hi in nodes if f==reqsafe('b','c','c')];assert hits==[(3068,3364),(3683,3979)],hits
    f=proposed('a','b','c')
    for mode in ['whole','narrow','direct-drop']:
      lo,hi=hits[-1] if mode!='whole' else (2746,4108)
      target=local('b','c','c')if mode!='whole'else f
      tokens=E.postfix(target);length=sum(len(E.flat(E.mac[x]))for x in tokens)
      if mode=='direct-drop':
        # The local request is the exact initial prefix of old SR, so keep every existing fragment.
        replacement=E.sp.closed_forest(tree,lo,hi-55)
        if isinstance(replacement,list):replacement=E.sp.serial(replacement)
        t=E.sp.apply_closed_splices(tree,{(lo,hi):replacement})
      else:
        tokens=('Z','L'+tokens[0])+tokens[1:]
        t=p.optimize(tree,lo,hi,tokens,width=4)
      rows=E.s.sites(t);gn=E.s.graph_intervals(rows);p.mapped_binding(g,gn,lo,hi,length)
      actual,_=E.parse(t,2746,4053);assert len(actual)==1 and actual[0][0]==f
      assert gn==E.s.graph_arithmetic(rows)[0]
      raw=E.s.compact(rows);filename=Path(base).stem+'-local-'+mode+'.json';(p.HERE/filename).write_bytes(raw)
      r={'base':base,'mode':mode,'old_span':[lo,hi],'metrics':E.s.metrics(t),'filename':filename,'sha256':hashlib.sha256(raw).hexdigest(),'new_core_primitives':1307,'tokens':E.postfix(f),'ast':f};reports.append(r);print(json.dumps(r),flush=True)
  (p.HERE/'local-result.json').write_text(json.dumps({'seconds':time.monotonic()-start,'results':reports},indent=2)+'\n')
if __name__=='__main__':main()
