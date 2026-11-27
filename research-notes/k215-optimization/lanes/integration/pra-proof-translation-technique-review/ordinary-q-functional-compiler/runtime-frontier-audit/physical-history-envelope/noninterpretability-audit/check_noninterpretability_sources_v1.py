"""Static source/pin/interface check only; no proof or machine execution."""
from pathlib import Path
import ast,hashlib,json,time,sys
OUT=Path(__file__).resolve().parent;ROOT=Path(__file__).resolve().parents[7]
PIN='ab65ffaded8a957b19d85b7c2f30635d3edad7a799343480c8c3339a979cbc14'
def run():
 start=time.perf_counter();raw=(OUT/'source-pins-v3.json').read_bytes()
 assert hashlib.sha256(raw).hexdigest()==PIN
 pins=json.loads(raw)
 for path,want in pins.items():
  data=(ROOT/path).read_bytes();assert len(data)==want['bytes']<3*1024*1024
  assert hashlib.sha256(data).hexdigest()==want['sha256'],path
 src=ROOT/'lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py'
 tree=ast.parse(src.read_text(encoding='utf-8'))
 assignments={t.id:n.value for n in tree.body if isinstance(n,ast.Assign) for t in n.targets if isinstance(t,ast.Name)}
 assert ast.literal_eval(assignments['RULE_NAMES'])==('K','S','Peirce','EF','UI','QK','V','EQ','Q','MP','GEN')
 expected_eq='''(
 close([0],Eq(x,x)),
 close([0,1],I(Eq(x,y),Eq(y,x))),
 close([0,1,2],I(Eq(x,y),I(Eq(y,z),Eq(x,z)))),
 close([0,1],I(Eq(x,y),Eq(Su(x),Su(y)))),
 close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Add(x,y),Add(z,u))))),
 close([0,1,2,3],I(Eq(x,z),I(Eq(y,u),Eq(Mul(x,y),Mul(z,u)))))
 )'''
 expected_q='''(
 close([0],Not(Eq(Su(x),Z))),
 close([0,1],I(Eq(Su(x),Su(y)),Eq(x,y))),
 close([0],Eq(Add(x,Z),x)),
 close([0,1],Eq(Add(x,Su(y)),Su(Add(x,y)))),
 close([0],Eq(Mul(x,Z),Z)),
 close([0,1],Eq(Mul(x,Su(y)),Add(Mul(x,y),x))),
 close([0],I(Not(Eq(x,Z)),Ex(1,Eq(Su(y),x))))
 )'''
 for name,expected in [('EQ_AXIOMS',expected_eq),('Q_AXIOMS',expected_q)]:
  assert ast.dump(assignments[name])==ast.dump(ast.parse(expected,mode='eval').body)
 funcs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
 final=ast.dump(ast.parse('require_refutation and previous[-1] != F',mode='eval').body)
 assert any(isinstance(n,ast.If) and ast.dump(n.test)==final for n in ast.walk(funcs['verify_fields']))
 assert len(assignments['EQ_AXIOMS'].elts)==6 and len(assignments['Q_AXIOMS'].elts)==7
 result={'status':'PASS_STATIC_PINS_AND_EXACT_INTERFACE','pin_count':len(pins),'manifest_sha256':PIN,'rule_count':11,'closed_equality_axioms':6,'closed_Q_axioms':7,'last_formula':'False','source_code_executed':False,'proof_replays':0,'machine_steps':0,'builds':0,'scope':'Checks source bytes and independently spelled static rule/axiom interface; mathematical uniformity and noninterpretability are source proofs subject to independent review.','seconds':time.perf_counter()-start}
 path=OUT/'check-receipt-v1.json'
 if path.exists():
  old=json.loads(path.read_text());old.pop('seconds');stable=dict(result);stable.pop('seconds');assert old==stable
 elif '--record' in sys.argv:
  with path.open('x',encoding='utf-8',newline='\n') as f:json.dump(result,f,indent=2);f.write('\n')
 else:raise SystemExit('Receipt absent; --record is for initial authorized save.')
 print(json.dumps({'pass':True,'seconds':result['seconds'],'receipt_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}))
if __name__=='__main__':run()
