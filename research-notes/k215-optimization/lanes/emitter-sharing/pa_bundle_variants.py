from pathlib import Path
import sys,json,hashlib,time,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'/'pa196-backend'))
import baseline as e,compile_k as k
from pa_word_dp import optimize
s,sp=e.s,e.sp;I,R,Q,E,N=e.I,e.R,e.Q,e.E,e.Nn
D=I(E('a','b'),Q('c',E('a','b')));V=I(R('a','b'),Q('c',R('a','b')))
reports=[]
for kind,seed in [('safe',k.safe),('positive',k.positive)]:
 for swap in [0,1]:
  a,b=(V,D)if swap else(D,V);f=N(I(a,I(b,seed('a','b','c'))));tokens=e.postfix(f);first=tokens[0]
  tok=('Z','L'+first)+tokens[1:] if first in ('a','b','c')else tokens
  started=time.monotonic();t=optimize(k.flip_h5(e.tree),2258,3658,tok,width=2);rows=s.sites(t)
  length=sum(len(e.flat(e.mac[x]))for x in tokens);ast,_=e.parse(t,2258,2258+length);assert ast[0][0]==f and len(ast)==1
  raw=s.compact(rows);name=f'pa-bundle-{kind}-{swap}.json';(HERE/name).write_bytes(raw)
  r={'file':name,'kind':kind,'V_first':swap,'metrics':s.metrics(t),'sha256':hashlib.sha256(raw).hexdigest(),'seconds':time.monotonic()-started,'token_count':len(tok),'scope':'Full guarded-bundle AST reparsed; guard and head5retained; physical allocation and new logical calibration remain.'};reports.append(r);print(json.dumps(r),flush=True)
(HERE/'pa-bundle-variants-result.json').write_text(json.dumps(reports,indent=2)+'\n')
