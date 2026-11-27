from pathlib import Path
import json,time,hashlib
import baseline as e
from pa_word_dp import optimize
from permute_heads import subst,perms
from head1_duals import forms
HERE=Path(__file__).parent

def main():
 base=HERE/'pa-round2-0-0-h5swap.json';tree=e.s.tree(json.loads(base.read_text()));old=e.s.graph_intervals(e.s.sites(tree));started=time.monotonic();reports=[]
 for lo,hi in [(476,812),(449,867),(422,922),(503,867),(449,786)]:
  for name,pi in [('control',0),('contra',1),('dual',2),('dual',4)]:
   if time.monotonic()-started>45:break
   target=subst(forms[name],pi);tok=tuple(x[0]for x in e.tokenize(tree,lo,503))+e.postfix(target)+tuple(x[0]for x in e.tokenize(tree,786,hi));first=tok[0]
   tok=('Z','L'+first)+tok[1:]if first in('a','b','c')else tok
   try:t=optimize(tree,lo,hi,tok,width=2)
   except(RuntimeError,ValueError,AssertionError)as ex:reports.append({'window':[lo,hi],'name':name,'perm':''.join(perms[pi]),'error':str(ex)});continue
   actual,_=e.parse(t,503,786);assert len(actual)==1 and actual[0][0]==target
   rr=e.s.sites(t);g=e.s.graph_intervals(rr);assert len(g)==len(old)
   for i,(x,y)in enumerate(zip(old,g)):
    if not 503<=i<786:assert x==y,(lo,hi,i)
   m=e.s.metrics(t);r={'window':[lo,hi],'name':name,'perm':''.join(perms[pi]),'metrics':m};reports.append(r)
   if m['dag_nodes']<=197 and m['maximum_zero_run']<=6:
    raw=e.s.compact(rr);out=f'pa-h1-context-{lo}-{hi}-{name}-'+''.join(perms[pi])+'.json';(HERE/out).write_bytes(raw);r['file']=out;r['sha256']=hashlib.sha256(raw).hexdigest()
   print(lo,hi,name,''.join(perms[pi]),m['dag_nodes'],m['maximum_zero_run'],flush=True)
 r={'seconds':time.monotonic()-started,'reports':reports};(HERE/'head1-context-result.json').write_text(json.dumps(r,indent=2)+'\n');print('seconds',r['seconds'])
if __name__=='__main__':main()
