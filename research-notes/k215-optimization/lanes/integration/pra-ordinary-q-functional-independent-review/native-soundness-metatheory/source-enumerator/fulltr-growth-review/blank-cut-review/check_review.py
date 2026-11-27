"""Independent source diagnostics only. No producer imports or machine execution."""
from pathlib import Path
import ast,hashlib,json,sys,time
HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'AGENTS.md').is_file() and (p/'lanes').is_dir())
BC='lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage/fulltr-growth-audit/blank-cut-composition/'
LB='lanes/logical-basis/bb195-metatheory/'
PINS={
 'proof':(BC+'blank-cut-composition-v2.txt','2935dde3f6ba801bb3155c1559662ab4cb5f4af9466739cc3cd3043655fff4b6'),
 'prior':(BC+'blank-cut-composition-v1.txt','f9fb25b3bdf8806f0cd393219908ad8f622a3fe05cc80baf7bb129cef082a8ad'),
 'diff':(BC+'blank-cut-v1-v2.diff','c49a12fb8b42e4cf9fbda4fb7aed47c244fc5577e02523a2b9b0302f858625e2'),
 'addendum':(BC+'verifier-capacity-source-addendum-v1.txt','3d6a24b7a49df52ca069f4bbd4d1f77d6d6623f08cf28cdc41d314a5b4b33607'),
 'handoff':(BC+'handoff-v2.json','ea1a24898a4fa453c1f1b59e73b5d9c84644c8589d1adcf4d3cbfa76ee636044'),
 'verifier':(LB+'ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'),
 'coding':(LB+'ordinary-q-proof-code-alignment.txt','d347c335ddf7415b463d695f9684639f3c6cb8ebf32e462f61287fed97aef788'),
 'correctness':(LB+'ordinary-q-flat-verifier-correctness.txt','456f0803a26390a1024901b0934172648e0f7ba37dea1064ccbe70784c2ea1dc'),
 'old_cut':(LB+'finite-family-and-cut-obstructions.txt','00c6625e81472d6d88b96c56bfb7573a13a1680897f56573f9dd458769ca1e97'),
 'omega':('lanes/bb196-lean-weak-theory/_OmegaProbe.lean','45b84f9026a35e088aecb8c2eb088deec4cd89327fed1c5977ac0eb9ea18f59e'),
 'log':('lanes/bb196-lean-weak-theory/reference/vendor__Foundation__Foundation__FirstOrder__Arithmetic__Exponential__Log.lean','0e334f86caddb1eb205909738096e73d9ec80a2c9b57f8c7469086f0da9be5d5'),
 'exp':('lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/Arithmetic/Exponential/Exp.lean','15be91e6592911e9225c3b28086a99475881b57638da51506d651df32bce4263'),
 'fulltr':(BC.rsplit('blank-cut-composition/',1)[0]+'fulltr-growth-proof-v2.txt','48cce4a30185a84c5c622411b90ee746e205586ade6ad27908d4f6be7fe5e958'),
 'source_envelope':('lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/source-history-envelope/guarded-source-history-envelope-v3.txt','c204a169f538fa90969eadd18ba97a3b76c7a9123befe4fca165151eff4a9074'),
 'physical_envelope':('lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/physical-history-envelope/guarded-physical-hfs-envelope-v2.txt','4d9d5792f5a20a4c896195fea5f65d315fc768b5163021b57321c5f02458b251'),
 'trace_formula':('lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/native-dense-trace-binding/native-dense-trace-proof-v1.txt','87b615a155ad089427da8dac4b4bef0d7e44bbddd297ca5191af703d85269cd2')}
def need(c,s):
 if not c:raise AssertionError(s)
def sha(b):return hashlib.sha256(b).hexdigest()
def cut_shape(s):
 for t in ('J_0(x) := x=x','Exp^(J_i)(x,y)','Exp^(L_i)(|y|*|x|,z)','m=max(x,y,16)','|a_(j+1)|=|a_j|^2+1','J_35(p) AND QRef(p) -> HFSHalt218'):
  need(t in s,'cut contract '+t)
def verifier_shape(s):
 t=ast.parse(s);assign={a.targets[0].id:a.value for a in t.body if isinstance(a,ast.Assign) and isinstance(a.targets[0],ast.Name)}
 need(ast.literal_eval(assign['RULE_NAMES'])==('K','S','Peirce','EF','UI','QK','V','EQ','Q','MP','GEN'),'original rule IDs')
 need([len(assign[k].elts) for k in ('EQ_AXIOMS','Q_AXIOMS','SCHEMAS')]==[6,7,4],'fixed schema counts')
 for text in ('if y==x: return out==a','if y in t_fv and free_in(a[2],x,b): return False','any(k>=len(previous) for k in ann)','previous[-1]!=F','if n>len(self.xs)-self.pos:',"raise ResourceLimit('field cap')"):
  need(text in s,'original verifier control '+text)
 return len(list(ast.walk(t)))
def main():
 st=time.process_time();wall=time.perf_counter();src={};pins={};neg=[]
 for key,(path,h) in PINS.items():
  b=(ROOT/path).read_bytes();need(len(b)<3*1024*1024,'artifact cap');need(sha(b)==h,'pin '+key)
  src[key]=b.decode('utf8');pins[key]={'path':path,'sha256':h,'bytes':len(b)}
 def rejects(name,f):
  try:f()
  except AssertionError:neg.append(name);return
  raise AssertionError('negative accepted: '+name)
 cut_shape(src['proof']);nodes=verifier_shape(src['verifier'])
 def physical_body(s):return s[s.index('\n2.'):s.index('\n8.')]
 need(physical_body(src['prior'])==physical_body(src['proof']),'unchanged physical sections2-7')
 need('!logDef l x ∧ !exponentialDef (l * l) y' in src['omega'],'frozen Omega-square')
 z=src['log'];need(z.index('section ISigma0')<z.index('lemma log_pos')<z.index('lemma Exponential.length_eq')<z.index('variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]'),'I-Sigma0 lemma scope')
 rejects('raw logarithmic cut replacing C1',lambda:cut_shape(src['proof'].replace('Exp^(L_i)(|y|*|x|,z)','True')))
 rejects('unrelativized logarithmic witness',lambda:cut_shape(src['proof'].replace('Exp^(J_i)(x,y)','Exp(x,y)')))
 rejects('floor log confused with length recurrence',lambda:cut_shape(src['proof'].replace('|a_(j+1)|=|a_j|^2+1','|a_(j+1)|=|a_j|^2')))
 rejects('unpaid J34 conclusion',lambda:cut_shape(src['proof'].replace('J_35(p) AND QRef(p) -> HFSHalt218','J_34(p) AND QRef(p) -> HFSHalt218')))
 rejects('capture accepted',lambda:verifier_shape(src['verifier'].replace('if y in t_fv and free_in(a[2],x,b): return False','if False: return False')))
 rejects('shadowed binder substituted',lambda:verifier_shape(src['verifier'].replace('if y==x: return out==a','if y==x: return True')))
 rejects('forward MP reference accepted',lambda:verifier_shape(src['verifier'].replace('any(k>=len(previous) for k in ann)','any(k>len(previous) for k in ann)')))
 rejects('nonrefutation final formula',lambda:verifier_shape(src['verifier'].replace('previous[-1]!=F','previous[-1]==F')))
 rejects('corrupted source pin',lambda:need(sha((src['omega']+' ').encode())==PINS['omega'][1],'pin'))
 cases=0
 for b in range(1,33):
  e=b-1
  for t in range(17):
   need(e*e+1<=b*b,'length of frozen Omega output')
   need((t*b+1)*b>=t*(e*e+1),'C1 second application bound');cases+=1
 for e in range(4,33):need(e*e>=2*e+2,'arithmetic closure threshold');cases+=1
 rejects('incorrect small closure threshold m>=4',lambda:need(1<<(7 .bit_length()-1)**2>=7*7,'m=7 counterexample'))
 for n in (512,513,1024,2048):
  e=4*n
  for _ in range(4):e=e*e
  need(e==(1<<32)*n**16,'four exact Omega-square calls')
  need(4096*n**5<e,'table-bit capacity');cases+=1
 for h in (9,10,16,32):
  need(h+26-26==h and h-9>=0,'two stage cut drop');cases+=1
 need(35-26==9 and 9-9==0,'J35 chain')
 result={'scope':'Finite source identity, AST inventory and small algebra diagnostics only; review-v2.txt supplies the mathematical audit',
  'pins':pins,'verifier_ast_nodes':nodes,'negative_controls':neg,'small_algebra_cases':cases,
  'physical_sections_2_through_7_unchanged':True,'producer_imports':0,'verifier_runs':0,'compiler_runs':0,'source_steps':0,'TM_steps':0,'proof_replay':0,'builds':0,'remote_actions':0,
  'process_seconds':time.process_time()-st,'elapsed_seconds':time.perf_counter()-wall}
 need(result['process_seconds']<25,'runtime cap');out=HERE/'independent-check.json'
 if '--record' in sys.argv:
  with out.open('x',encoding='utf8',newline='\n') as f:json.dump(result,f,indent=2);f.write('\n')
 else:
  old=json.loads(out.read_text());new=dict(result)
  for k in ('process_seconds','elapsed_seconds'):old.pop(k);new.pop(k)
  need(old==json.loads(json.dumps(new)),'stable receipt')
 print(json.dumps({'pass':True,'negative_controls':len(neg),'small_algebra_cases':cases,'process_seconds':result['process_seconds'],'receipt_sha256':sha(out.read_bytes())}))
if __name__=='__main__':main()
