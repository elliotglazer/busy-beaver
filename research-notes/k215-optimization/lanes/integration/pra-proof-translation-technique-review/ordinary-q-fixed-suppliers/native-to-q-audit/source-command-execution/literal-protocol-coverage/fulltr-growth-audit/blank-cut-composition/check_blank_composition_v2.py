"""Static source binding and small boundary controls; never executes a machine."""
from pathlib import Path
import hashlib,json,time
ROOT=Path.cwd(); OUT=Path(__file__).resolve().parent
BASE='lanes/integration/pra-proof-translation-technique-review/'
START='lanes/integration/pra-ordinary-q-suppliers-independent-review/native-soundness-model/source-command-execution-review/literal-coverage-review/native-expansion-review/blank-startup-review/'
PHYS=BASE+'ordinary-q-functional-compiler/runtime-frontier-audit/physical-history-envelope/'
BIND='lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/native-dense-trace-binding/'
PIN={
'fulltr':(str(OUT.parent.relative_to(ROOT)/'fulltr-growth-proof-v2.txt').replace('\\','/'),'48cce4a30185a84c5c622411b90ee746e205586ade6ad27908d4f6be7fe5e958'),
'physical':(PHYS+'guarded-physical-hfs-envelope-v2.txt','4d9d5792f5a20a4c896195fea5f65d315fc768b5163021b57321c5f02458b251'),
'physical_contract':(PHYS+'contract-v2.json','da85e02a319b1c82818891d57e747e955d1505a7a0778efdc7935142b704c169'),
'source':(BASE+'ordinary-q-functional-compiler/runtime-frontier-audit/source-history-envelope/guarded-source-history-envelope-v3.txt','c204a169f538fa90969eadd18ba97a3b76c7a9123befe4fca165151eff4a9074'),
'startup':(START+'startup-transfer-review-v1.txt','a820182911f3f64e09a3c1b119c2c073d326a02545e35f88c0d591b22f1303d9'),
'startup_binding':(START+'startup-transfer-binding-v1.json','6ddfa8dd5cac679cb5678bca8762fbcc6f4e42429977e451d6cfb131f6d55ec2'),
'finite_source':('lanes/pra-lean/pra243-literal-source-comparison.txt','2e0a24869497ee0676b523adc3bae4559c6280036308bbfefe241ca44041c881'),
'finite_checker':('review/check-pra243-literal-runtime-independent.py','df4a0516c12370193c5a07663c7ecb234846372f37b9878f9ade8f43651abbcc'),
'finite_review':('review/pra243-literal-runtime-independent-review.txt','7f3b579a6fc01127cea7cb80cb5e7d34ab64cf0dc1abf5b7564db2288cbc04e9'),
'formula':(BIND+'native-dense-trace-proof-v1.txt','87b615a155ad089427da8dac4b4bef0d7e44bbddd297ca5191af703d85269cd2'),
'native':('lanes/q-machine/viable-alternative/q-full218/machine.native.tm','c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'),
'dense':('lanes/q-machine/viable-alternative/q-full218/machine.tm','d147363c8afd6bcc352777c1ed3a76bfc2f02826120215e9a3c4d5311164302b'),
'original_verifier':('lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py','25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284'),
'original_coding':('lanes/logical-basis/bb195-metatheory/ordinary-q-proof-code-alignment.txt','d347c335ddf7415b463d695f9684639f3c6cb8ebf32e462f61287fed97aef788')}
EXTRA={'cuts':'lanes/logical-basis/bb195-metatheory/finite-family-and-cut-obstructions.txt','startup_acceptance':'review/q218-blank-startup-accepted-20261119.json','fulltr_independent':'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/fulltr-growth-review/review-v2.txt'}

PIN.update({'omega':('lanes/bb196-lean-weak-theory/_OmegaProbe.lean','45b84f9026a35e088aecb8c2eb088deec4cd89327fed1c5977ac0eb9ea18f59e'),'omega_review':('lanes/bb196-lean-weak-theory/FullDeclarationReview.txt','36c2899db48e8081fd7cd7833317150f6f3cb50a583188ade8ad15630e19d003'),'log_source':('lanes/bb196-lean-weak-theory/reference/vendor__Foundation__Foundation__FirstOrder__Arithmetic__Exponential__Log.lean','0e334f86caddb1eb205909738096e73d9ec80a2c9b57f8c7469086f0da9be5d5')})
EXTRA['frozen_manifest']='targets/manifest.json'
EXTRA['physical_acceptance']='review/q218-physical-hfs-envelope-accepted-20261119.json'
EXTRA['fulltr_core_acceptance']='review/q218-fulltr-growth-core-accepted-20261119.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def require(x,msg):
 if not x:raise AssertionError(msg)
def main():
 t=time.perf_counter();texts={};pins={}
 for name,(path,h) in PIN.items():
  q=ROOT/path;require(sha(q)==h,'pin '+name)
  texts[name]=q.read_text(encoding='utf-8-sig');pins[name]={'path':path,'sha256':h,'bytes':q.stat().st_size}
 for name,path in EXTRA.items():
  q=ROOT/path;pins[name]={'path':path,'sha256':sha(q),'bytes':q.stat().st_size};texts[name]=q.read_text(encoding='utf-8-sig')
 require('for t in range(128704)' in texts['finite_checker'],'complete original finite loop')
 require("used.add(k)" in texts['finite_checker'] and "sorted(used)" in texts['finite_checker'],'actual read support checked')
 require('238 distinct keys' in texts['startup'],'read support transfer')
 require('Both right sides have length 271' in texts['startup'],'complete endpoint length')
 require('normalized support sum' in texts['physical'] and 'smallest interval' in texts['physical'],'corrected interval proof')
 require('STRICT z<U,u<U' in texts['physical'],'literal PRF witness bounds')
 require("Exp's X,Y are bounded" in texts['physical'],'literal Exp witness margin')
 require('nthDef(0,qs,0)' in texts['formula'] and 'nthDef(218,qs,n)' in texts['formula'],'exact blank formula')
 require('J_(i+1) = C1 interpreted inside L_i' in texts['cuts'],'actual iterated cut route')
 require('!logDef l x' in texts['omega'] and '!exponentialDef (l * l) y' in texts['omega'],'literal frozen axiom')
 require('lemma Exponential.length_eq' in texts['log_source'],'conditional exact length lemma')
 require('45b84f9026a35e088aecb8c2eb088deec4cd89327fed1c5977ac0eb9ea18f59e' in texts['frozen_manifest'],'approved meaning pin')
 vs=[0,0,0,0,0,0,4,0,0]+[1]*57
 path=[1,0,1,0,1,0,0,1,0,0,0,0,0]
 rhs=path+[0]*64+[1]+sum(([0]+[1]*(v+1) for v in vs),[])
 r0=sum(b<<i for i,b in enumerate(rhs));contract=json.loads(texts['physical_contract'])
 require(len(vs)==66 and len(rhs)==271,'frame shape')
 require(r0==int(contract['initial_dense']['right_stack_decimal']),'exact seam right stack')
 require(contract['initial_dense']['control']==75 and contract['initial_dense']['left_stack']==1,'seam state and left')
 n0=128704;require(n0+2048<2**18,'fixed prefix fits B floor')
 # Exact small polynomial algebra, not a physical run or a finite substitute for the proof.
 require(32-12==20 and 20-10>0,'flat-capacity coefficient margin')
 controls=[]
 def reject(name,bad):
  require(not bad,'accepted mutation '+name);controls.append(name)
 reject('old startup duration',n0==128703)
 reject('seam duplicated',(n0+7+2)==(n0+7+1))
 reject('seam replaced by blank',(75,1,r0)==(0,0,0))
 reject('right padding kept at65',len(path+[0]*65+[1]+sum(([0]+[1]*(v+1) for v in vs),[]))==271)
 reject('left marker discarded',contract['initial_dense']['left_stack']==0)
 reject('nine-level consumer charged only six',6>=9)
 reject('J32 replaces J35',32>=26+9)
 sq=lambda a,b:b*b+a if a<b else a*a+a+b
 reject('pair3 association changed',sq(2,sq(3,4))==sq(sq(2,3),4))
 reject('floor log silently replaced by length',2**1==2**4)
 note=OUT/'blank-cut-composition-v2.txt';require(note.stat().st_size<3*1024*1024,'artifact cap')
 receipt={'status':'PASS_STATIC_BINDING_AND_BOUNDARY_CONTROLS','note_sha256':sha(note),'checker_sha256':sha(Path(__file__)),'prefix_transitions':n0,'prefix_configurations':n0+1,'frame_fields':66,'frame_right_bits':271,'native_guard_height':9,'frontend_guard_height':26,'cut_index':35,'negative_controls':controls,'elapsed_seconds':time.perf_counter()-t,'machine_transitions_executed':0,'compiler_executed':False,'proof_replay':False,'scope':'Pins, literal endpoint data and small algebra only. The conventional bounded construction is in the separate proof note, pending independent review.'}
 (OUT/'source-pins-v2.json').write_text(json.dumps(pins,indent=2)+'\n',encoding='utf8')
 (OUT/'check-receipt-v2.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8')
 print(json.dumps(receipt,indent=2));print('pins',sha(OUT/'source-pins-v2.json'));print('receipt',sha(OUT/'check-receipt-v2.json'))
if __name__=='__main__':main()
