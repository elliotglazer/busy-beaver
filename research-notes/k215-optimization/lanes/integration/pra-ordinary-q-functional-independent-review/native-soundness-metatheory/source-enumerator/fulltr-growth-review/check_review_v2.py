"""Independent source pins and small growth inequalities, not compiler execution."""
from pathlib import Path
import hashlib,json,re,time,sys
HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/'AGENTS.md').is_file())
B='lanes/integration/pra-proof-translation-technique-review/'
A=B+'ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage/fulltr-growth-audit/'
PINS={
 A+'fulltr-growth-proof-v2.txt':'48cce4a30185a84c5c622411b90ee746e205586ade6ad27908d4f6be7fe5e958',
 A+'fulltr-growth-v1-v2.diff':'26bc5a089484070f13d4b1068a62386f9c79d39a4fc7eb4d56d780669fc65d84',
 A+'handoff-v2.json':'75b01c436f3827d43492fdf293f66431907f7af02ea57d60fef8d2d0197cec29',
 A+'check_growth_sources_v2.py':'049920dadfaccf43d5dc177cd6afd66378b783d3ff2f0e9d2422c4341012e24b',
 A+'input-pins-v2.json':'5f41515913c09365f83271d6333396970ef5279c057350bfd4a8a1572610c9a7',
 A+'check-receipt-v2.json':'01bb1a367be11065a136a780f95f8b0fc98ea605ef867278f85a1673d3a5ae90',
 A+'fulltr-growth-proof-v1.txt':'3736313a4df58d0204ed10596cc0a1db9645570a14f3ae02ecd7409403756730',
 'lanes/integration/pra-ordinary-q-root-composition/root-composition-v2.txt':'18e3962b46968b0e3499403d8358f9168927fc5ddad8605692aed11ef0d940fd',
 B+'ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt':'96c79a673e3eceb0d0b44ce959868224065af3a6e824eddabac740babc39852a',
 B+'ordinary-q-functional-compiler/macro-expansion-convention-v2.txt':'9a3d2a6a99e1f979ca8efaf1698a1e79035f896db02f753cf2d801fe96044fae',
 B+'ordinary-q-fixed-suppliers/fixed-supplier-construction-v1.txt':'a016eeef6e27ef61375944861415080e1f3f378d846995f975ebfba8340ce082',
 B+'relational-row-compiler/pra-intermediate-relational-row-compiler.txt':'505a42c4aece3ee70345105f95602e545fa0b438f4770b61c950aa49b07aeef3',
 B+'ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt':'cfed43604a0db171450538b98d0b913437f0a2da2d53cd653ce959256b75e9a4',
 B+'ui-normal-form-consumer/pra-positive-alpha-comparison-corollary-v2.txt':'c6fbb6f3e8fb7566441dd35ecb65e4190ce1e4d7e457a6ad57b7717272b5d8b6',
 B+'pra-positive-vta-corollary.txt':'d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b',
 B+'fixed-library-instantiation-append-lemma.txt':'493e289904945ec4a99e45cdc6b18d8a8c3ee3496d8efa8d66374983ac65a36d',
 B+'ordinary-q-functional-compiler/canonical-supplier-binding-v2.txt':'7135126741a062280af1e6cbccf5ec45e7d8c0e0df434ee6fc4eadb707e19572',
 B+'ordinary-q-fixed-suppliers/reserve-hygiene-addendum-v1.txt':'f74113a319fa32e4c0ee57c2a15294a2ebceb2789550689a7fd87b3e9655bf63',
 B+'ordinary-q-fixed-suppliers/functional-interface-addendum-v1.txt':'4616288a7a7be4f0654d2b1f69d81f9c98d765364f2fc27a89fecda1351f2e75',
 B+'ordinary-q-fixed-suppliers/fixed-supplier-contracts-v2.json':'186c8793ff89c473805b92426e8e02edc297f8ae331adee884063e93cc5f4836',
 B+'ordinary-q-functional-compiler/runtime-frontier-audit/source-history-envelope/guarded-source-history-envelope-v3.txt':'c204a169f538fa90969eadd18ba97a3b76c7a9123befe4fca165151eff4a9074',
 'lanes/logical-basis/bb195-metatheory/ordinary-q-proof-code-alignment.txt':'d347c335ddf7415b463d695f9684639f3c6cb8ebf32e462f61287fed97aef788',
 'lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py':'25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
 'lanes/logical-basis/bb195-metatheory/finite-family-and-cut-obstructions.txt':'00c6625e81472d6d88b96c56bfb7573a13a1680897f56573f9dd458769ca1e97',
}

def need(x,label):
 if not x:raise AssertionError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def cons(a,b):return 1+(a+b)*(a+b+1)//2+b

def main():
 start=time.process_time();wall=time.perf_counter();texts={};pins={}
 for p,h in PINS.items():
  data=(ROOT/p).read_bytes();need(len(data)<3*1024*1024,'artifact cap')
  need(sha(data)==h,'source pin '+p);texts[p]=data.decode('utf-8-sig');pins[p]={'sha256':h,'bytes':len(data)}
 functional=texts[B+'ordinary-q-functional-compiler/pra-ordinary-q-functional-compiler-v2.txt']
 ui=texts[B+'ui-normal-form-consumer/pra-ui-normal-form-consumer-v2.txt']
 positive=texts[B+'pra-positive-vta-corollary.txt']
 native=texts['lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt']
 phases=re.findall(r'phase([0-6]) ([A-Za-z]+):',functional)
 need(phases==list(zip(map(str,range(7)),['Value','VI','FI','TS','FS','UI','Rows'])),'literal phase order')
 need('No lower phase calls a higher one.' in functional,'phase acyclicity')
 need('TS recurses on original u and FS on' in functional,'recursion arguments')
 need('w=max(4, bitlength(n+1), bitlength(1+max stored row field))' in ui,'minimal Pack width')
 need('Search the finite box n,w,B,W,r0,r1<=Z' in ui,'actual six-dimensional Unpack search')
 need('no uniqueness across different packet widths is assumed.' in ui,'no canonical decoding premise')
 need('Only the value Sel(B;B,F) is used.' in positive,'actual stopped Choose')
 need('course-of-values tabulation through k=0,...,c' in positive,'code-indexed RawR retained')
 need('finite Boolean fold up to its bound' in positive,'literal bounded-formula characteristic function')
 need('Exp(w*(4+12*n),W)' in native and 'W,r0,r1<=Z_X' in native,'actual Unpack box equations')

 negatives=[]
 def reject(name,f):
  try:f()
  except (AssertionError,ValueError):negatives.append(name);return
  raise AssertionError('negative accepted '+name)
 reject('missing phase',lambda:need(len(phases[:-1])==7,'phase count'))
 reject('reversed variance-independent phase order',lambda:need(phases[::-1]==phases,'phase order'))
 reject('packet value treated as bit width',lambda:need(255<=(255).bit_length(),'value versus width'))
 reject('frontend levels omitted from source cut',lambda:need(6>=26+6,'J32 required'))
 reject('J32 attached to hypothetical nine-level consumer',lambda:need(32>=26+9,'J35 required'))
 reject('unchanged raw E9 attached to frontend',lambda:need(9>=26+9,'height composition'))

 # Arithmetic consequence of ANY successful witness, with no actual packet
 # validity or proof compilation claimed for these synthetic dimension tuples.
 def dimension_bounds(z,n,w):
  need(z>0 and n>=1 and w>=4,'positive dimensions')
  e=w*(4+12*n);W=1<<e
  need(W<=(z+1)**13,'supplied witness box')
  ell=(z+1).bit_length()+2
  need(e<=13*ell and n<=13*ell and w<=13*ell,'all-witness dimension bound')
  return ell
 dimensions=0
 for n in range(1,5):
  for w in range(4,9):
   e=w*(4+12*n);z=(1<<((e+12)//13))-1
   dimension_bounds(z,n,w);dimensions+=1
 reject('Unpack dimensions without packet-power box',lambda:dimension_bounds(1,2,7))
 reject('zero-row decode',lambda:dimension_bounds(9999,0,4))
 reject('width below native minimum',lambda:dimension_bounds(9999,1,3))

 # Same-phase recurrence checks on small integers only. The universal bound
 # is derived in the review; samples do not prove a uniform tower estimate.
 recurrence_cases=0
 for c in (2,3):
  for d in (2,4):
   for low in (0,3):
    x=1;initial=x;base=d*(initial+low+4)
    for k in range(3):
     need(x+2<=base**((c+1)**(k+1)),'F-star small arithmetic')
     x=(d*(x+low+2))**c-2;recurrence_cases+=1

 # Tree coding test includes combs with unbounded-by-fixed-arity nesting.
 # No FullTr syntax, native packet or source proof is generated here.
 tree_cases=0
 for a in (0,1,3,7):
  code=a;occ=0
  for depth in range(8):
   code=cons(code,a);occ+=1
   need((code+1).bit_length()<=(1<<(4*occ+4))*((a+1).bit_length()+4),'arbitrary-tree coarse bound')
   tree_cases+=1
 reject('linear-in-depth numeric-value claim',lambda:need(cons(cons(7,7),7)<=7+2,'quadratic cons growth'))

 result={'scope':'Finite source identity and small arithmetic diagnostics; universal growth/T correctness require the separate mathematical review',
  'pins':pins,'phase_order':phases,'negative_controls':negatives,
  'synthetic_dimension_cases':dimensions,'synthetic_recurrence_cases':recurrence_cases,'synthetic_cons_tree_cases':tree_cases,
  'producer_imports':0,'FullTr_calls':0,'native_replays':0,'source_or_TM_steps':0,'builds':0,'remote_actions':0,
  'process_seconds':time.process_time()-start,'elapsed_seconds':time.perf_counter()-wall}
 need(result['process_seconds']<25,'process cap')
 out=HERE/'independent-check.json'
 if '--record' in sys.argv:
  with out.open('x',encoding='utf8',newline='\n') as f:json.dump(result,f,indent=2);f.write('\n')
 else:
  old=json.loads(out.read_text());new=dict(result)
  for k in ('process_seconds','elapsed_seconds'):old.pop(k);new.pop(k)
  need(old==json.loads(json.dumps(new)),'stable receipt')
 print(json.dumps({'pass':True,'controls':len(negatives),'process_seconds':result['process_seconds'],'receipt_sha256':sha(out.read_bytes())}))

if __name__=='__main__':main()
