"""Bounded K214 startup checkpoint producer, absolute sparse tape only.
No symbolic shortcuts, input/output files outside this lane, or Lean build.
"""
from pathlib import Path
import hashlib,json,re,time
ROOT=Path(__file__).resolve().parents[3]
OUT=Path(__file__).resolve().parent
TABLE='lanes/emitter-sharing/unfold1305-214/candidate.native.tm'
SOURCE='lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
EXPECTED_TABLE='a5bcfb8b3dd9462719840c494665213fcbf4f1393584e3ef3e605bb6c21f01bf'
EXPECTED_SOURCE='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
N=58142
CHUNK=128

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 started=time.monotonic()
 assert digest(ROOT/TABLE)==EXPECTED_TABLE
 assert digest(ROOT/SOURCE)==EXPECTED_SOURCE
 rows={}
 lines=(ROOT/TABLE).read_text().splitlines()
 assert lines[0]=='#! start 74'
 for line in lines[1:]:
  match=re.fullmatch(r'(\d+) ([01]) ([01]) ([LR]) (\d+)',line)
  assert match,line
  q,b,w,d,n=match.groups();key=(int(q),int(b))
  assert key not in rows
  rows[key]=(int(w),-1 if d=='L' else 1,int(n))
 assert len(rows)==428 and all((254,b)not in rows for b in (0,1))
 source=json.loads((ROOT/SOURCE).read_text())
 assert len(source)==4363 and source[25]==['100000','CD',8]
 manifest=json.loads((ROOT/'lanes/integration/k-safe-negative214/manifest.json').read_text())
 labels={int(k):v for k,v in manifest['native_to_dense'].items()}
 q=74;head=0;ones=set();checkpoints=[];readrows=set();first_target=None
 def capture(tick):
  lo=min(ones|{head});hi=max(ones|{head-1})
  left=''.join('1' if p in ones else '0' for p in range(head-1,lo-1,-1)).rstrip('0')
  right=''.join('1' if p in ones else '0' for p in range(head,hi+1)).rstrip('0')
  checkpoints.append({'step':tick,'q':q,'dense_q':labels[q],'head':head,'l':left,'r':right})
 physical=[0,0,0,0,0,0,2,0,0]+[1]*26
 target_right='100000'+'0'*42+'1'+''.join('0'+'1'*(v+1)for v in physical)
 target_relative={-1}|{i for i,b in enumerate(target_right)if b=='1'}
 capture(0)
 for t in range(1,N+1):
  read=int(head in ones);readrows.add((q,read))
  w,d,q=rows[(q,read)]
  if w:ones.add(head)
  else:ones.discard(head)
  head+=d
  if q==84 and {p-head for p in ones}==target_relative and first_target is None:first_target=t
  if t%CHUNK==0 or t==N:capture(t)
  if t%1024==0:assert time.monotonic()-started<24,'24-second bound'
 assert first_target==N
 assert checkpoints[-1]['q']==84 and checkpoints[-1]['dense_q']==75
 assert checkpoints[-1]['head']==-2 and checkpoints[-1]['l']=='1'
 assert checkpoints[-1]['r']==target_right
 assert len(physical)==35 and len(checkpoints)==456
 pins=[TABLE,SOURCE,'lanes/integration/k-safe-negative214/manifest.json','lanes/integration/k-safe-negative214/machine.tm','lanes/k214-lean/Runtime/NativeTable.lean','lanes/bb196-lean-build/pa196/M6/Zip.lean','lanes/bb196-lean-build/pa196/M6/Runtime.lean','lanes/bb196-lean-build/pa196/M6/Source/PhysicalRegisters.lean','lanes/bb196-lean-build/pa196/PA196/Frame.lean','lanes/bb196-lean-build/pa196/PA196/Startup/Data.lean']
 data={'format':'k214-startup-zipper-checkpoints-v1','status':'EXTERNAL_GENERATED_NOT_KERNEL_CHECKED','table':TABLE,'table_sha256':EXPECTED_TABLE,'steps':N,'segment_bound':CHUNK,'segment_count':len(checkpoints)-1,'checkpoint_encoding':{'l':'bit string nearest head first, at positions head-1,head-2,...','r':'bit string starting at head, then head+1,...','trimming':'No trailing zero bits; all omitted cells are zero.','step_count':'Each transition writes current cell, moves, then enters next control. All rows exist.'},'target':{'native_control':84,'dense_control':75,'source_control':{'at':25},'source_site':source[25],'physical_header_span':48,'padding_after_path':42,'frame_parameter_n':0,'frame_extra':0,'physical_file':physical,'physical_register_map':[6,2,0,4,3,7,8,5,1],'logical_registers':[2,0,0,0,0,0,0,0,0],'source_boundary':'C(25,2,0,0,(0,0,0,0))','l':'1','r':target_right,'absolute_head':-2},'input_pins':[{'path':f,'sha256':digest(ROOT/f)}for f in pins],'generator_sha256':digest(Path(__file__)),'read_rows':[list(x)for x in sorted(readrows)],'first_target_step':first_target,'checkpoints':checkpoints}
 p=OUT/'startup-checkpoints.json';b=(json.dumps(data,separators=(',',':'))+'\n').encode()
 assert len(b)<3*1024*1024
 p.write_bytes(b)
 print(json.dumps({'status':'GENERATED','steps':N,'segments':len(checkpoints)-1,'last_segment_steps':N-checkpoints[-2]['step'],'bytes':len(b),'seconds':time.monotonic()-started,'sha256':digest(p)}))
if __name__=='__main__':main()
