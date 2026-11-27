from pathlib import Path
import sys,json,hashlib,itertools
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as e
from pa_word_dp import optimize
from pa_dup import dup
from pa_retention import examine
e.mac['D']=dup
src=HERE.parent/'formula-encoding/pa196-backend/pa-head-permuted-0.json';tree=e.s.tree(json.loads(src.read_text()))
expected=[e.I(e.E('a','b'),e.Q('c',e.E('a','b'))),e.I(e.R('a','b'),e.Q('c',e.R('a','b')))]
reports=[]
for d,v in [(1,0),(0,1),(1,1)]:
 tok=()
 for op,flag in [('E',d),('R',v)]:tok+=('a','b',op)+(('D',)if flag else('a','b',op))+('c','Q','I')
 st=[]
 for k in tok:
  if k in ('a','b','c'):st.append(k)
  elif k=='D':st.append(st[-1])
  else:
   b,a=st.pop(),st.pop();st.append((k,b,a)if k=='Q'else(k,a,b))
 assert st==expected
 new=optimize(tree,2258,2746,tok,width=3);rows=e.s.sites(new);raw=e.s.compact(rows);p=HERE/f'pa-dup-Delta{d}-V{v}.json';p.write_bytes(raw)
 r=examine(p);r.update(sha256=hashlib.sha256(raw).hexdigest(),semantic_AST_verified=True,macro_contract_status='bounded numerical checks; universal proof not yet formalized');reports.append(r)
 print(json.dumps({k:r[k]for k in ['source','metrics','new_roles','fixed_states']}),flush=True)
(HERE/'pa-dup-candidates-result.json').write_text(json.dumps(reports,indent=2)+'\n')
