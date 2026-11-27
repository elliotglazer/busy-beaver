from pathlib import Path
import hashlib,json,time
START=time.perf_counter()
ROOT=Path.cwd()
P=ROOT/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage/fulltr-growth-audit/blank-cut-composition'
O=Path(__file__).resolve().parent
B=O.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
expected={
 'blank-cut-composition-v1.txt':'f9fb25b3bdf8806f0cd393219908ad8f622a3fe05cc80baf7bb129cef082a8ad',
 'handoff-v1.json':'22a336a299cda94f58b7652ee5125147be765a996f92df8377940ce3826d4331',
 'source-pins-v1.json':'2d2a778b68e43b48adcc2b418705c96571bda2dae2d055add95435f1aa69b73a'}
for f,h in expected.items(): assert sha(P/f)==h,(f,'pin')
pins=json.loads((P/'source-pins-v1.json').read_text(encoding='utf-8'))
for k,v in pins.items():
 p=ROOT/v['path']; assert sha(p)==v['sha256'],(k,'source pin')
 assert p.stat().st_size==v['bytes'] and v['bytes']<3*1024*1024,(k,'size')
prior={
 'startup-transfer-review-v1.txt':'a820182911f3f64e09a3c1b119c2c073d326a02545e35f88c0d591b22f1303d9',
 'startup-transfer-binding-v1.json':'6ddfa8dd5cac679cb5678bca8762fbcc6f4e42429977e451d6cfb131f6d55ec2',
 'physical-hfs-envelope-review/review-note-v2.txt':'d4ab29f15bd75a8631b534c0924e7527876ca751c31190ff5732bb9b9c01728e',
 'physical-hfs-envelope-review/handoff-v2.json':'109dd2efb8cbdc93a7349e4594b1416fbcca276280119b78b86d40b592f5488c'}
for f,h in prior.items(): assert sha(B/f)==h,(f,'prior review pin')
a=json.loads((B/'startup-transfer-binding-v1.json').read_text(encoding='utf-8'))
# Rehash the actual former finite proof, review, checker and checkpoint bytes;
# do not execute the old checker or expand/reparse the 504 saved checkpoints.
for p,h in a['inputs'].items(): assert sha(ROOT/p)==h,(p,'startup premise')
e=a['endpoint']; N=128704
assert a['steps']==N and a['read_row_count']==238 and a['checkpoints']==504
assert a['segments']==503 and a['segment_lengths']=={'256':502,'192':1}
assert e['native_state']==84 and e['absolute_head']==-2 and e['source_site']==50
assert e['gap_parameter']==13 and e['left']=='1' and len(e['right'])==271
assert e['physical_file']==[0,0,0,0,0,0,4,0,0]+[1]*57
assert e['logical_registers']==[4]+[0]*8
num=lambda bits:sum((c=='1')<<i for i,c in enumerate(bits))
R=num(e['right']); Rformula=149+2**77+2**78*(2878122+6*2**22*((8**57-1)//7))
assert R==Rformula and R.bit_length()==271
assert e['path']=='1010100100000'
assert e['right'].startswith(e['path']+'0'*64+'1')
controls=[]
def reject(label,claim):
 assert not claim,label
 controls.append(label)
reject('lost left marker',num(e['left'])==0)
reject('truncated prefix header zero',e['right'].startswith(e['path'][:-1]+'0'*64+'1'))
reject('old elapsed time',N==128703)
reject('frame interpreted as blank',R==0)
# Abstract index checks are finite diagnostics, not a TM execution or theorem.
def select(j,m):
 assert 0<=j<=N+m
 return ('boot',j) if j<=N else ('suffix',j-N)
assert select(N,1)==('boot',N) and select(N+1,1)==('suffix',1)
assert select(N-1,1)==('boot',N-1)
for m in (0,1,2,17,129):
 assert (N+1)+m==N+m+1
 for j in (0,N-1,N):
  if j<N+m:
   owner=('boot',j) if j<N else ('suffix',j-N)
   assert owner[0]==('boot' if j<N else 'suffix')
reject('seam duplicated',N+2+1==N+1+1)
reject('seam edge assigned suffix index one',(N-N)==1)
reject('skip C1 after seam',select(N+1,2)==('suffix',2))
# At m=0 the index construction is defined, but a terminal suffix is impossible:
# it would require the same control to equal both working75 and terminal218.
reject('zero-length terminal suffix',75==218)
# Concrete scalar diagnostics of the universally proved algebra. No towers.
bs=(N+2049,2**18,2**19,10**6)
cases=0
for b in bs:
 assert N+2048<b
 for m in (0,1,b//2,b-1):
  L=N+m;d=L+2048
  assert L<2*b and d<2*b and L+1<=d
  assert N+1<d and m+272<d
  assert (2*b)*(2+3*(L+1)) < 32*b*b
  assert (2*b)*(6*b+5)<32*b*b
  assert 16*d<32*b
  cases+=1
reject('drop fixed prefix from size parameter',N+1<2048)
reject('unpaid prefix can fit arbitrary B',N+2048<1024)
# Formula/cap audit belongs to the source note; this check pins its statement.
text=(P/'blank-cut-composition-v1.txt').read_text(encoding='utf-8')
for marker in ['nthDef(0,qs,0)','nthDef(0,ls,0)','nthDef(0,rs,0)',
 'nthDef(218,qs,L)','J_35(p) AND QRef(p) -> HFSHalt218',
 'Valid218(z,n,w,Bpack,Wpack,r,n)','E9((n+w+v3+256)^8)']:
 assert marker in text,marker
terms=lambda x:1+sum(terms(y) for y in x.values()) if isinstance(x,dict) else 1+sum(terms(y) for y in x) if isinstance(x,list) else 1
res={'status':'PASS_STATIC_BINDING_AND_FINITE_CONTROLS','candidate_sha256':expected['blank-cut-composition-v1.txt'],
 'review_scope':'Conventional source review; script checks identities/pins and finite index/scalar diagnostics only. No theorem is inferred from diagnostics.',
 'checker_sha256':sha(Path(__file__)),'producer_source_pins':len(pins),'former_startup_pins':len(a['inputs']),
 'prior_review_pins':prior,'steps_in_consumed_prior_proof':N,'read_rows_in_consumed_prior_proof':238,
 'startup_endpoint':{'native_control':84,'dense_control':75,'left':1,'right':R,'right_bits':271},
 'seam':'D_N0=Boot_N0=C_0 exactly once; edge j=N0 is C_0 to C_1',
 'scalar_cases':cases,'negative_controls':controls,'seconds':time.perf_counter()-START,
 'new_tm_steps':0,'proof_replays':0,'expanded_hfs_graphs':0,'new_lean_targets':0}
assert terms(res)<50000
payload=json.dumps(res,indent=2)+'\n';assert len(payload.encode())<3*1024*1024
(O/'check-receipt-v1.json').write_text(payload,encoding='utf-8')
print(json.dumps({'status':res['status'],'seconds':res['seconds'],'controls':len(controls),'receipt_sha256':sha(O/'check-receipt-v1.json')}))
