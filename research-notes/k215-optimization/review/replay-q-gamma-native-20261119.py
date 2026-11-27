"""Root replay of the read, pinned Gamma0/1 native reviewers; no proof expansion."""
from pathlib import Path
from datetime import datetime,timezone
import ast,argparse,hashlib,json,time,difflib
ROOT=Path(__file__).resolve().parent.parent
BASE=ROOT/'lanes/integration/q-old-output-gamma01-independent-review'
PINS={
 'support':[(0,'review_gamma0.py','d63ccf3613122cf47ab0b504badd774ccf37dec8301e1263dba9bcb68de83278'),(1,'review_gamma1.py','4ea6b02bc3ed496cf9ca36a16e42a87dbca4ca4f2f1bcd3a2cfd9e65cbe24950')],
 'row':[(0,'review_gamma0_stage2.py','94354b36458b30245f5225fb88a6bfa4591b752e38239ef7f9395e65746cc646'),(1,'review_gamma1_stage2_v2.py','253ac9a8ba533f182a2e80acb373c8f8400ee862a1d957aa40fd7773068e22db')]
}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('stage',choices=PINS);ap.add_argument('--receipt');args=ap.parse_args()
start=time.monotonic();results=[]
if args.stage=='support':
 a=(BASE/'review_gamma0.py').read_text();b=(BASE/'review_gamma1.py').read_text()
 assert b==a.replace('INDEX=0','INDEX=1',1)
else:
 for a,b,d in [('review_gamma1.py','review_gamma1_stage2_v2.py','gamma1-stage2-v2-vs-stage1.diff'),('review_gamma1_stage2_v2.py','review_gamma0_stage2.py','gamma0-stage2-vs-gamma1-stage2.diff')]:
  expected=list(difflib.unified_diff((BASE/a).read_text().splitlines(True),(BASE/b).read_text().splitlines(True)))[2:]
  assert expected==(BASE/d).read_text().splitlines(True)[2:]
for index,name,pin in PINS[args.stage]:
 p=BASE/name;assert sha(p)==pin
 body=[];removed=0
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Try):break
  if isinstance(st,ast.Assert) and ast.unparse(st.test)=='not OUT.exists()':removed+=1;continue
  body.append(st)
 assert removed==1
 env={'__file__':str(p)}
 exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env)
 env['run']();r=env['report']
 expected='INDEPENDENT_OLD_OUTPUT_GAMMA_SUPPORT_NATIVE_PASS' if args.stage=='support' else f'INDEPENDENT_OLD_OUTPUT_GAMMA{index}_OUTPUT_ROW_NATIVE_PASS'
 assert r['status']==expected and r['gamma']==index
 results.append(r)
 assert time.monotonic()-start<25
report={'status':'ROOT_GAMMA01_'+args.stage.upper()+'_REPLAY_PASS','utc':datetime.now(timezone.utc).isoformat(),'runner_sha256':sha(Path(__file__)),'aggregate_seconds':time.monotonic()-start,'method':'Read pinned independent scripts and source changes; replayed exact source, actual native dependencies, consumed numeric guards and corruption controls. Only existing-output assertion and receipt-writing suffix omitted.','results':results,'scope':'Exact stage implications only; no full Gamma, intended-theory, literal-machine or kernel claim.'}
if args.receipt:
 out=ROOT/'review'/args.receipt
 assert out.parent.resolve()==(ROOT/'review').resolve() and out.suffix=='.json'
 raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
 with out.open('xb')as f:f.write(raw)
 print(json.dumps({'receipt':str(out),'sha256':sha(out)}))
print(json.dumps({'status':report['status'],'aggregate_seconds':report['aggregate_seconds'],'components':[{'gamma':r['gamma'],'export':r['exact_export'],'rows':r['native']['root_rows'],'reachable':r['native']['reachable_rows'],'controls':len(r['proof_negative_controls'])}for r in results]},indent=2))
