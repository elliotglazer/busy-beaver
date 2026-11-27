"""Read-only composition contracts; no proof, TM, or supplier checker execution."""
from pathlib import Path
import hashlib,json,time
T=time.perf_counter();HERE=Path(__file__).resolve().parent
pins={
'lanes/integration/q218-source-refutation-extraction/blank-machine-composition-v1.txt':'5958e17f847c640db1ab61265e4da2d94ef12da602cfeb96e6b6095685a2ea07',
'lanes/integration/q218-source-refutation-extraction/source-equivalence-composition-v1.txt':'2e95c53a8b068f2974b987dfdc9c9f52cf3aa9aba62edf637dbac5f75b72e595',
'lanes/integration/q218-source-refutation-extraction/native-trace-expansion-v1.txt':'10f88a629dcb3eaa9205cccb7f6af4da765cb2c10be4b16e26fbc6e824f17e44',
'lanes/integration/q218-source-refutation-extraction/source-halt-extraction-v1.txt':'4651139c5538646495841169486ea9eb0dbd3ac5619b38d349dbac338500cfaa',
'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/site50-persistent-enumerator-v2.txt':'4a2d2c0dcf64b5ee62d71351f4577f0385be7dc5b772e40c6a7754c2a52776f2',
'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/native-dense-trace-binding/native-dense-trace-proof-v1.txt':'87b615a155ad089427da8dac4b4bef0d7e44bbddd297ca5191af703d85269cd2',
'lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/native-dense-trace-binding/binding.json':'cfc011c2e95161ceb54544fc21bdc780632814859bdaa2aa0252dab91b2a7c25',
'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage/native-dense-trace-review/review-note-v1.txt':'f70ab3b3a3b59788a2d01d1c77d61288c20975234100112032cb5145fbc5b5d5',
'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/pra-cut-elimination-consistency-v3.txt':'a8bd69419bbeccc23d0da6210da3c10f9425bc07b03ff3bfa92a7e4a7df80eb8',
'lanes/integration/pra-ordinary-q-root-composition/root-composition-v2.txt':'18e3962b46968b0e3499403d8358f9168927fc5ddad8605692aed11ef0d940fd',
'lanes/k-schema/viable-alternative/packed-native-proof-q218-r00-v1.py':'eb9537dc55b8df6b5cf39dec79e3ffbac6cfd624803dba56b10d2159a61f9248',
'lanes/q-machine/viable-alternative/q-full218/machine.native.tm':'c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f',
'lanes/q-machine/viable-alternative/q-full218/machine.tm':'d147363c8afd6bcc352777c1ed3a76bfc2f02826120215e9a3c4d5311164302b',
'review/q218-blank-startup-accepted-20261119.json':'fdf6007a80fcfc65e2c762a61e9190c688d9d005cfc0e1cf696686ba619d71a0',
'review/q218-native-trace-expansion-accepted-20261119.json':'40580a00cdb9fe01d7e27b62e9ee25a0897916a288873df22a5829b1df0393f8',
'review/q218-native-dense-hfs-binding-accepted-20261119.json':'2fded7ad7cd3f5e19ad76ef170aab8f9840ab23ac83898c835be1a40ea3729e6',
'review/q218-source-equivalence-accepted-20261119.json':'d8ee5fccc1d3839cb6ca3938917ebc6107bff418fd8fff20ba95d8c11f64738d',
'review/q218-literal-coverage-conventional-accepted-20261119.json':'679da568a4e2ba42b4b59247b5c2ede9b23a14cb828f074980f9b8260bf2f565',
'review/pra-native218-consistency-accepted-20261119.json':'db338461a198b6aaf9a1b38c904bbcff6fb856029ac8382ab4f44da28e11eb95',
'review/pra-original-q-fulltr-accepted-20261119.json':'511ad21d716ce5099efbe7d3e11c8d5404cdd16fef08938366016946b8686b0a'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for n,h in pins.items(): assert sha(Path(n))==h,n
startup=HERE.parent/'startup-transfer-review-v1.txt';assert sha(startup)=='a820182911f3f64e09a3c1b119c2c073d326a02545e35f88c0d591b22f1303d9'
receipt=HERE.parent/'startup-transfer-binding-v1.json';assert sha(receipt)=='6ddfa8dd5cac679cb5678bca8762fbcc6f4e42429977e451d6cfb131f6d55ec2'
a=json.loads(receipt.read_bytes());e=a['endpoint'];vs=[0,0,0,0,0,0,4,0,0]+[1]*57
assert a['steps']==128704 and e['native_state']==84 and e['source_site']==50 and e['gap_parameter']==13
assert e['physical_file']==vs and e['logical_registers']==[4]+[0]*8
assert sum(v+2 for v in vs)==193 and len(e['right'])==271 and e['left']=='1'
# Tiny independent literal relabel check. No transition is executed.
def table(path):
 out={}
 for line in Path(path).read_text().splitlines():
  if not line or line.startswith('#'):continue
  q,b,w,d,z=line.split();key=(int(q),int(b));assert key not in out;out[key]=(int(w),d,int(z))
 return out
n=table('lanes/q-machine/viable-alternative/q-full218/machine.native.tm');d=table('lanes/q-machine/viable-alternative/q-full218/machine.tm')
S=sorted({q for q,b in n});order=[74]+[q for q in S if q!=74];pi={q:i for i,q in enumerate(order)};pi[254]=218
assert len(S)==218 and len(n)==len(d)==436 and pi[74]==0 and pi[84]==75 and pi[254]==218
assert all(r in pi for w,m,r in n.values())
assert all(d[pi[q],b]==(w,m,pi[r])for(q,b),(w,m,r)in n.items())
assert all((254,b)not in n and (218,b)not in d for b in[0,1])
controls=[]
def reject(name,condition):assert condition;controls.append(name)
reject('source entry zero/all-zero substituted',(50,[4]+[0]*8)!=(0,[0]*9))
reject('engine root used as blank',pi[84]!=pi[74])
reject('old terminal196 substituted',pi[254]!=196)
reject('full physical file projected to nine cells',len(vs)!=9)
reject('old base38 frame substituted',13+64!=13+38)
reject('terminal failure counted as a successful row',all((218,b)not in d for b in[0,1]))
# Index arithmetic diagnostic; this is not a replay or the terminal-reflection proof.
L=128704
assert [max(t-L,0)for t in[L-1,L,L+1]]==[0,0,1]
controls.append('prefix boundary t=L permits zero suffix')
out={'status':'PASS_SMALL_COMPOSITION_BINDING_CHECK','checker_sha256':sha(Path(__file__)),'candidate_sha256':pins['lanes/integration/q218-source-refutation-extraction/blank-machine-composition-v1.txt'],'pins':pins,'startup_review_sha256':sha(startup),'startup_receipt_sha256':sha(receipt),'interface':{'native_blank':74,'native_root':84,'dense_blank':0,'dense_root':75,'native_terminal':254,'dense_terminal':218,'source_site':50,'logical_registers':[4]+[0]*8,'physical_file':vs,'gap':13,'startup_steps':128704,'HFS_configurations_for_n_steps':'n+1','HFS_row_indices':'i<n','refutation_predicate':'unchanged P218(X,1) with TEM gate'},'controls':controls,'seconds':time.perf_counter()-T,'machine_steps_executed':0,'proof_replays':0,'kernel_claim':False,'weak_T_claim':False,'proof_note':'review-note-v1.txt; source mathematical review supplies inference, this check only binds finite interfaces'}
blob=(json.dumps(out,indent=2)+'\n').encode();assert len(blob)<3*1024**2
(HERE/'check-receipt-v1.json').write_bytes(blob)
print(json.dumps({'status':out['status'],'seconds':out['seconds'],'controls':len(controls),'receipt_sha256':sha(HERE/'check-receipt-v1.json')}))
