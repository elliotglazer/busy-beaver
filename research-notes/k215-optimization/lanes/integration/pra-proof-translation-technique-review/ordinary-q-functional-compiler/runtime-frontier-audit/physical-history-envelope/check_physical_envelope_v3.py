"""Fixed source/frame/table/coefficient checks only. No trace or HFS expansion."""
from pathlib import Path
import hashlib,json,time,sys
ROOT=Path(__file__).resolve().parents[6];OUT=Path(__file__).resolve().parent
MANIFEST_PIN='6bb4beb01db93427702405938a37024688fe2ba65969f73415a6aac91e9aa1e3'
def check():
 start=time.perf_counter();raw=(OUT/'source-pins-v2.json').read_bytes()
 assert hashlib.sha256(raw).hexdigest()==MANIFEST_PIN
 pins=json.loads(raw)
 for path,expected in pins.items():
  b=(ROOT/path).read_bytes();assert len(b)==expected['bytes']<3*1024*1024
  assert hashlib.sha256(b).hexdigest()==expected['sha256'],path
  if 'lf_normalized_sha256' in expected:assert hashlib.sha256(b.replace(b'\r\n',b'\n')).hexdigest()==expected['lf_normalized_sha256']
 prefix='lanes/q-machine/viable-alternative/q-full218/'
 def table(name):
  result={}
  for line in (ROOT/(prefix+name)).read_text().splitlines():
   if not line.strip() or line.startswith('#'):continue
   q,b,w,d,t=line.split();key=int(q),int(b)
   assert key not in result and b in ('0','1') and w in ('0','1') and d in ('L','R')
   result[key]=(int(w),d,int(t))
  return result
 native=table('machine.native.tm');dense=table('machine.tm')
 labels=sorted({q for q,b in native});assert len(labels)==218 and 254 not in labels
 order=[74]+[q for q in labels if q!=74];pi={q:i for i,q in enumerate(order)};pi[254]=218
 assert pi[74]==0 and pi[84]==75 and pi[254]==218
 assert len(native)==len(dense)==436
 for q in labels:
  for b in (0,1):
   w,d,t=native[q,b];assert t in pi;assert dense[pi[q],b]==(w,d,pi[t])
 assert set(dense)=={(q,b) for q in range(218) for b in (0,1)}
 sites=json.loads((ROOT/(prefix+'source.sites.json')).read_text())
 path=[int(c) for c in sites[50][0]]
 assert path==[1,0,1,0,1,0,0,1,0,0,0,0,0]
 vs=[0,0,0,0,0,0,4,0,0]+[1]*57
 filebits=[]
 for v in vs:filebits +=[0]+[1]*(v+1)
 right=path+[0]*(13+64-len(path))+[1]+filebits
 def bits(seq):return sum(b*(1<<i) for i,b in enumerate(seq))
 r0=bits(right)
 assert len(vs)==66 and sum(v+2 for v in vs)==len(filebits)==193
 assert len(right)==271 and right[-1]==1 and bits([1])==1
 assert bits(path)==149 and bits(filebits[:22])==2878122
 assert (8**57-1)%7==0
 assert r0==149+2**77+2**78*(2878122+6*2**22*((8**57-1)//7))
 # The initial interval has272 cells; verify the local scalar min/max lemma
 # on small nonnegative endpoints. These are not machine transitions.
 assert 271-(-1)+1==272 and 271<2048
 interval_cases=0
 for lo in range(9):
  for hi in range(lo,9):
   for head in range(lo,hi+1):
    for delta in (-1,1):
     nxt=head+delta
     if nxt<0:continue
     nlo=min(lo,nxt);nhi=max(hi,nxt)
     assert nlo<=nxt<=nhi and lo-nlo+nhi-hi<=1
     assert nhi-nlo+1<=hi-lo+2
     interval_cases+=1
 # These are fixed frame constants, not a run of the machine.
 assert 65536*1235<2**27
 assert 32**3>2*32**2+27
 assert 4*32**3>2*32**3+7
 assert 256**4>=3*256**3+2
 # Coefficient checks for the flat-packet capacity and vector recurrence.
 assert 4*32==128 and 2**7==128
 assert 2*(3*32+5)<32*32
 assert 2**11==2048 and 2**12>2048+2
 assert 512==2**9 and 16==4*4
 # Exponential gap used for16th-power auxiliary witness margin.
 assert 2**8==256 and 256>16
 result={'status':'PASS_FIXED_SOURCE_FRAME_TABLE_AND_COEFFICIENT_CHECKS','pins_manifest_sha256':MANIFEST_PIN,'rows':436,'native_to_dense_frame_controls':[84,75],'frame':{'site':50,'padding':13,'file_entries':66,'encoded_file_length':193,'left_bits':[1],'right_length':271,'left_stack':1,'right_stack_decimal':str(r0),'right_sha256':hashlib.sha256(bytes(right)).hexdigest()},'bounds':{'source':'k<=H=2^(V^2), V=2^(p^3)','native_steps':'m<=65536*H*(5*H+1230)<B=2^(V^3)','physical_packet_capacity':'EP=2^(32B^2), EP^4<local E3(p^4)','literal_HFS':'all new Vec/nth/Seq witnesses<E4(16*(m+2048))','local_HFS_guard':'E6(p^4)','native_physical_guard':'E6((n+w+v3+256)^8)','native_HFS_guard':'E9((n+w+v3+256)^8)'},'scope':'Source pins, all finite text-table row identities, static271-bit initial frame and small coefficient checks only. Conventional T induction argument is in the source note and requires independent review.','interval_scalar_cases':interval_cases,'machine_steps_executed':0,'HFS_witnesses_expanded':0,'builds':0,'seconds':time.perf_counter()-start}
 dest=OUT/'check-receipt-v3.json'
 if dest.exists():
  saved=json.loads(dest.read_text());saved.pop('seconds');stable=dict(result);stable.pop('seconds');assert saved==stable
 elif '--record' in sys.argv:
  with dest.open('x',encoding='utf-8',newline='\n') as f:json.dump(result,f,indent=2);f.write('\n')
 else:raise SystemExit('Receipt absent; --record is only for initial authorized save.')
 print(json.dumps({'pass':True,'seconds':result['seconds'],'receipt_sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'native_to_dense_frame':[84,75],'left_stack':1,'right_bit_length':r0.bit_length()}))
if __name__=='__main__':check()
