"""Bounded static source checks only: no Lean, proof generator, or machine execution."""
from pathlib import Path
import re,json,hashlib,time,sys
HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'AGENTS.md').is_file() and (p/'lanes').is_dir())
PA=ROOT/'lanes/bb196-lean-build/pa196';PROJECT=ROOT/'lanes/champion-lean-build/project'
FILES={
 'adapter':HERE/'K214NativeCalculus/Adapter.lean',
 'binding':HERE/'K214NativeCalculus/SourceBinding.lean',
 'recipe':ROOT/'lanes/k214-lean/native-canonical-calculus-adapter.txt',
 'basic':PA/'PA196/Logic/Basic.lean',
 'basis':PA/'M6/Logic/RestrictedImplication.lean',
 'cantor':PA/'M6/Source/Cantor.lean',
 'emitter':PROJECT/'Champion/K214/Semantic/NumericEmitter.lean',
 'seed':PROJECT/'Champion/K214/Semantic/NumericSeed.lean',
 'lake':PA/'lakefile.toml','toolchain':PA/'lean-toolchain'}
KNOWN={'basic':'28913a0ecf46a2dff0b933155659fa0b03d5ebd390223f42b6aa902f5d6835ce','basis':'279a4c43fa64d8f1e1032d9bcee571eb1d40937ad0e860c0af7ebfedf8411eee'}
def need(b,m):
 if not b:raise AssertionError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def decomment(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s.startswith('/-',i):depth+=1;i+=2
  elif depth and s.startswith('-/',i):depth-=1;i+=2
  elif depth:i+=1
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 need(depth==0,'closed comments');return ''.join(out)
def balanced(s):
 stack=[];pairs={')':'(',']':'[','}':'{'}
 for c in s:
  if c in '([{':stack.append(c)
  elif c in pairs:need(stack and stack.pop()==pairs[c],'balanced delimiters')
 need(not stack,'closed delimiters')
def def_body(s,name):
 m=re.search(r'^def '+re.escape(name)+r'\b(.*?)(?=^\S|\Z)',s,re.M|re.S)
 need(m is not None,'definition '+name);head,body=m.group(1).split(':=',1)
 params=[]
 for group in re.findall(r'\(([^():]+)\s*:\s*Nat\)',head):params.extend(group.split())
 return params,body.strip()
OPAQUE={'wim':2,'wel':2,'wal':2,'weq':2,'wn':1,'wex':2}
def expand(defs,name,args):
 if name in OPAQUE:return (name,*args)
 params,body=defs[name];need(len(params)==len(args),'arity '+name);env=dict(zip(params,args))
 tokens=re.findall(r'[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()]',body);pos=0
 def atom():
  nonlocal pos
  need(pos<len(tokens),'token availability');t=tokens[pos];pos+=1
  if t=='(':
   a=atom();need(pos<len(tokens) and tokens[pos]==')','close expression');pos+=1;return a
  if t.isdigit():return int(t)
  if t in env:return env[t]
  count=OPAQUE[t] if t in OPAQUE else len(defs[t][0])
  a=[atom() for _ in range(count)]
  return expand(defs,t,a)
 result=atom();need(pos==len(tokens),'whole expression '+name);return result

def main():
 start=time.process_time();src={};pins={};neg=[]
 for key,path in FILES.items():
  b=path.read_bytes();need(len(b)<3*1024*1024,'file cap');h=sha(b)
  if key in KNOWN:need(h==KNOWN[key],'known pin '+key)
  pins[key]={'path':path.relative_to(ROOT).as_posix(),'sha256':h,'bytes':len(b)};src[key]=b.decode('utf8')
 a=decomment(src['adapter']);binding=decomment(src['binding']);balanced(a);balanced(binding)
 for code in [a,binding]:
  need(code.lstrip().startswith('module'),'module header');need('@[expose] public section' in code,'exposed definitions')
  need(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',code),'no unchecked producer')
  need('PA196.Logic.Derivation' not in code,'no foreign proof supplier')
  need('ImplicationBasis' not in code,'no foreign producer import')
 def constructors(name):
  block=a.split('inductive '+name+' : Nat → Type where',1)[1].split('\n\n',1)[0]
  return re.findall(r'^  \| ([A-Za-z0-9]+)',block,re.M)
 need(constructors('NativeProof')==['mp','all','h1','h2','h3','h4','h5','h6','r8','gate'],'native rule inventory')
 need(constructors('CanonicalProof')==['mp','all','r1','r2','r3','r4','r5','r6','r8','gate'],'canonical rule inventory')
 need(a.count('| gate (a b c : Nat) : c ≠ a → c ≠ b →')==2,'two exact guard pairs')
 need('c ≠ a ∧' not in a and 'a ≠ b' not in a,'no extra distinctness')
 need('def nativeZero : NativeProof 0 := .r8 0 0 0 0 (Nat.le_refl 0)' in a,'derived native zero')
 need('def canonicalZero : CanonicalProof 0 := .r8 0 0 0 0 (Nat.le_refl 0)' in a,'derived canonical zero')
 for t in ['| .all a h => .all a (nativeToCanonical h)','| .all a h => .all a (canonicalToNative h)',
           '| .gate a b c hca hcb => nativeGateOfCanonical a b c hca hcb',
           '| .gate a b c hca hcb => canonicalGateOfNative a b c hca hcb']:
  need(t in a,'closed proof map '+t)
 basic={n:def_body(src['basic'],n) for n in ['head1','head2','head3','head4','head6','rho8','eqVac','memVac']}
 names=['mem','subsetCode','requestCode','responseCode','closureCode','coreCode','bundleCode','nativeGate','canonicalGate','nativeHead5']+['canonicalHead'+str(i) for i in range(1,7)]
 own={**basic,**{n:def_body(a,n) for n in names}}
 old={**basic,**{n:def_body(src['seed'],n) for n in ['subCode','requestCode','responseCode','closureCode','coreCode','gateCode']},'nativeHead5':def_body(src['emitter'],'nativeHead5')}
 vs=['a','b','c'];rows=[]
 for n in ['requestCode','responseCode','closureCode','coreCode']:
  args=['a','b','c','p'][-len(own[n][0]):];need(expand(own,n,args)==expand(old,n,args),'seed '+n);rows.append(n)
 need(expand(own,'subsetCode',vs)==expand(old,'subCode',vs),'subset binding')
 need(expand(own,'nativeGate',vs)==expand(old,'gateCode',vs),'actual gate binding')
 need(expand(own,'nativeHead5',['D','H'])==expand(old,'nativeHead5',['D','H']),'accepted H5 binding')
 def swap(t):
  need(t[0]=='wim' and t[2][0]=='wim','exchange input');return ('wim',t[2][1],('wim',t[1],t[2][2]))
 maps=[('canonicalHead1',vs[:2],'nativeHead5',['b','a'],False),
       ('canonicalHead2',vs,'head6',vs,True),('canonicalHead3',vs,'head3',['a','c','b'],True),
       ('canonicalHead4',vs,'head2',vs,False),('canonicalHead5',vs,'head4',['c','a','b'],False),
       ('canonicalHead6',['a','c'],'head1',['a','c'],False)]
 for cn,ca,nn,na,exchange in maps:
  left=expand(own,cn,ca);right=expand(own,nn,na);need(left==(swap(right) if exchange else right),'head equation '+cn)
  need(right==(swap(left) if exchange else left),'inverse head equation '+cn);rows.append(cn)
 target=('wn',('wim',expand(own,'eqVac',vs),('wim',expand(own,'memVac',['b','a','c']),expand(own,'coreCode',['a','b','c','c']))))
 need(expand(own,'canonicalGate',vs)==target,'same core canonical gate')
 # Static mutations change definitions only. No proof tree is instantiated.
 def reject(label,ok):need(not ok,'corruption survived '+label);neg.append(label)
 reject('old H5 orientation',expand(own,'nativeHead5',['d','h'])==('wex','d',('weq','d','h')))
 reject('unswapped H5 equality',expand(own,'nativeHead5',['d','h'])==('wex','h',('weq','d','h')))
 reject('transposed canonical core',expand(own,'coreCode',['a','b','c','c'])==expand(own,'coreCode',['b','a','c','c']))
 reject('missing membership reversal',expand(own,'canonicalGate',vs)==expand(own,'nativeGate',vs))
 reject('omitted head2 exchange',expand(own,'canonicalHead2',vs)==expand(own,'head6',vs))
 reject('omitted head3 exchange',expand(own,'canonicalHead3',vs)==expand(own,'head3',['a','c','b']))
 need('if c = a ∨ c = b then 0 else nativeGate a b c' in a,'actual zero branch')
 need('if c = a ∨ c = b then 0 else gateCode a b c' in src['emitter'],'source zero branch')
 # Complete local import traversal. Installed Std/Foundation/Mathlib stay explicit boundaries.
 roots=[HERE,PROJECT,PA];seen={};boundary=set();queue=['K214NativeCalculus.Adapter','K214NativeCalculus.SourceBinding']
 while queue:
  mod=queue.pop()
  if mod in seen or mod in boundary:continue
  rel=Path(*mod.split('.')).with_suffix('.lean');path=next((r/rel for r in roots if (r/rel).is_file()),None)
  if path is None:boundary.add(mod);continue
  b=path.read_bytes();need(len(b)<3*1024*1024,'import file cap')
  text=decomment(b.decode('utf8'));imports=re.findall(r'^(?:public )?import ([A-Za-z0-9_.]+)',text,re.M)
  seen[mod]={'path':path.relative_to(ROOT).as_posix(),'sha256':sha(b),'bytes':len(b),'imports':imports};queue.extend(imports)
 need(not any(m.endswith(('.Nonhalting','.Equiconsistency','.Bridge','.UpperBound')) for m in seen),'no endpoint import')
 result={'scope':'Static definitions/import/rule inventory; no Lean elaboration or proof execution', 'pins':pins,
  'local_import_closure':dict(sorted(seen.items())),'external_import_boundaries':sorted(boundary),
  'symbolic_definition_equations':rows,'inverse_row_equations':6,'negative_definition_controls':neg,
  'adapter_tokens':len(re.findall(r'\S+',a)),'binding_tokens':len(re.findall(r'\S+',binding)),
  'lean_runs':0,'native_proof_runs':0,'source_proof_runs':0,'machine_steps':0,'remote_actions':0,
  'process_seconds':time.process_time()-start}
 need(result['adapter_tokens']<50000 and result['binding_tokens']<50000,'token caps');need(result['process_seconds']<25,'time cap')
 out=HERE/'static-check-v1.json'
 if '--record' in sys.argv:
  with out.open('x',encoding='utf8',newline='\n') as f:json.dump(result,f,indent=2);f.write('\n')
 else:
  old=json.loads(out.read_text());new=dict(result);old.pop('process_seconds');new.pop('process_seconds');need(old==json.loads(json.dumps(new)),'stable source snapshot')
 print(json.dumps({'pass':True,'local_imports':len(seen),'external_boundaries':len(boundary),'controls':len(neg),'process_seconds':result['process_seconds'],'receipt_sha256':sha(out.read_bytes())}))
if __name__=='__main__':main()
