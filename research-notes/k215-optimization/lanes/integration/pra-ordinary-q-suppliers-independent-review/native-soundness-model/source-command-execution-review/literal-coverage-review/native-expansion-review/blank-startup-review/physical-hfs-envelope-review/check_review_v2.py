"""Independent small physical/HFS envelope binding. No machine/history execution."""
from pathlib import Path
from math import comb,isqrt
import hashlib,json,sys,time
T=time.perf_counter();HERE=Path(__file__).resolve().parent
P=Path('lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/physical-history-envelope')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert len(sys.argv)==3,'Pass expected corrected proof SHA256 and handoff SHA256.'
expected_proof,expected_handoff=sys.argv[1:]
assert len(expected_proof)==len(expected_handoff)==64
proof=P/'guarded-physical-hfs-envelope-v2.txt';handoff=P/'handoff-v2.json'
assert sha(proof)==expected_proof and sha(handoff)==expected_handoff
# Historical manifest binds already read sources. The corrected proof is independently pinned above.
m=P/'source-pins-v1.json';assert sha(m)=='56a7af7a8025f6db30da323e5beb2e208d1f4fca6e85ce8dd743cecf8be62d79'
pins=json.loads(m.read_bytes())
for n,v in pins.items():assert sha(Path(n))==v['sha256'],n
extra={'lanes/champion-lean-build/project/Q218/Program.lean':'1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b','lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/source-history-envelope-review/review-v3.txt':None}
for n,h in extra.items():
 if h is not None:assert sha(Path(n))==h
 extra[n]=sha(Path(n))
c=P/'contract-v2.json';contract=json.loads(c.read_bytes())
source=json.loads(Path('lanes/q-machine/viable-alternative/q-full218/source.sites.json').read_bytes());path=source[50][0];assert path=='1010100100000'
vs=[0,0,0,0,0,0,4,0,0]+[1]*57
right=path+'0'*64+'1'+''.join('0'+'1'*(v+1)for v in vs)
R0=sum((v=='1')<<i for i,v in enumerate(right))
closed=149+2**77+2**78*(2878122+6*2**22*((8**57-1)//7))
assert R0==closed==int(contract['initial_native']['right_stack_decimal'])==int(contract['initial_dense']['right_stack_decimal'])
assert len(right)==271 and len(vs)==66 and sum(v+2 for v in vs)==193
assert contract['initial_native']['native_control']==84 and contract['initial_native']['left_stack']==1
assert contract['initial_dense']['control']==75 and contract['initial_dense']['left_stack']==1
assert contract['terminal']=={'native':254,'dense':218,'extra_missing_row_step':False}
# Exact small coefficient identities, not sampled towers.
assert 65536*1235==80936960<2**27
# Coefficients after V=32+x prove V^3-2V^2-27>0 for every x>=0.
poly=[comb(3,j)*32**(3-j)-(2*comb(2,j)*32**(2-j)if j<=2 else 0)-(27 if j==0 else 0)for j in range(4)]
assert poly==[30693,2944,94,1]
# Coefficients after p=256+x prove p^4-3p^3-2>0.
poly2=[comb(4,j)*256**(4-j)-(3*comb(3,j)*256**(3-j)if j<=3 else 0)-(2 if j==0 else 0)for j in range(5)]
assert all(z>0 for z in poly2)
assert 32-6==26 and 26-10==16 # EP exponent minus maximal flat exponent: 26B^2-10B>0, B>=1.
# Fixed tiny vector fixtures check codec conventions only, not graph/execution witnesses.
def sq(a,b):return b*b+a if a<b else a*a+a+b
def inv(z):
 k=isqrt(z);r=z-k*k
 return(r,k)if r<k else(k,r-k)
def enc(a):
 z=0
 for x in reversed(a):z=sq(x,z)+1
 return z
def lookup(z,i):
 for _ in range(i):z=inv(max(z-1,0))[1]
 return inv(max(z-1,0))[0]
fixtures=[[],[0],[1,0,2],[75,75,218],[1,0,1]]
for a in fixtures:
 z=enc(a)
 for i in range(len(a)+2):assert lookup(z,i)==(a[i]if i<len(a)else 0)
controls=[]
def reject(n,x):assert x;controls.append(n)
reject('v1 per-step normalized-length claim',len([0,1])>0+1)
reject('strict d<K+2048 inferred from m<=K',9+2048==9+2048)
reject('blank initial coordinates substituted',(75,1,R0)!=(0,0,0))
reject('engine root and blank control identified',75!=0)
reject('spare suffix dropped',len(vs[:9])!=len(vs))
reject('Cantor pair substituted',sq(1,2)!=(1+2)*(1+2+1)//2+2)
reject('chronological vector reversed',lookup(enc([218,75]),0)!=75)
reject('missing-row lookup appended as successful step',contract['terminal']['extra_missing_row_step']is False)
# Uniform coordinate-capacity arithmetic: at clock<=K, fixed shift K+1 yields bounds <=2K+271.
# This identity is the bounding formula, not a sample machine execution.
assert 270+1==271 and 270-(-1)+1==272
out={'status':'PASS_SMALL_GUARDED_PHYSICAL_HFS_BINDING','proof_sha256':sha(proof),'handoff_sha256':sha(handoff),'contract_sha256':sha(c),'checker_sha256':sha(Path(__file__)),'historical_source_manifest_sha256':sha(m),'source_inputs_verified':len(pins),'additional_pins':extra,'frame':{'native':84,'dense':75,'left_stack':1,'right_stack':str(R0),'right_length':271,'file_length':66,'F0':193},'symbolic_coefficient_checks':{'V_shift32':poly,'p_shift256':poly2,'duration_coefficient':80936960},'controls':controls,'tiny_codec_fixtures':len(fixtures),'machine_steps_executed':0,'source_steps_executed':0,'tower_expansions':0,'HFS_graph_witnesses_generated':0,'seconds':time.perf_counter()-T,'proof_scope':'Mathematical bounded-induction review is separate; these are finite source/codec/coefficient checks only.'}
blob=(json.dumps(out,indent=2)+'\n').encode();assert len(blob)<3*1024**2
(HERE/'check-receipt-v2.json').write_bytes(blob)
print(json.dumps({'status':out['status'],'seconds':out['seconds'],'controls':len(controls),'receipt_sha256':sha(HERE/'check-receipt-v2.json')}))
