"""Independent bounded checker: trimmed two-list zipper matching M6.Zip.
Does not import or execute the checkpoint producer or symbolic runtime.
"""
from pathlib import Path
import hashlib,json,re,time
ROOT=Path(__file__).resolve().parents[3]
OUT=Path(__file__).resolve().parent

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def parse_table(path):
 lines=path.read_text().splitlines();result={}
 for line in lines:
  if line.startswith('#!'):continue
  q,read,write,direction,nextq=line.split()
  key=(int(q),read)
  assert key not in result
  assert read in ('0','1') and write in ('0','1') and direction in ('L','R')
  result[key]=(write,direction=='R',int(nextq))
 return result

def main():
 started=time.monotonic();p=OUT/'startup-checkpoints.json';packet=json.loads(p.read_text())
 assert packet['format']=='k214-startup-zipper-checkpoints-v1'
 for pin in packet['input_pins']:assert digest(ROOT/pin['path'])==pin['sha256'],pin['path']
 table=parse_table(ROOT/packet['table']);assert len(table)==428
 # Bind each literal native transition to the exact already-checked Lean data module.
 native=(OUT/'NativeTable.lean').read_text(encoding='utf-8')
 pattern=r'^  \| (\d+), b => if b then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)$'
 leanrows={}
 for row in re.findall(pattern,native,re.M):
  q,w1,d1,n1,w0,d0,n0=row
  for bit,w,d,n in [('1',w1,d1,n1),('0',w0,d0,n0)]:
   leanrows[int(q),bit]=('1'if w=='true'else'0',d=='true',int(n))
 assert leanrows==table
 assert '| _, _ => none' in native
 # All rows of the accepted rooted dense/native correspondence, not one sampled path.
 accepted=json.loads((ROOT/'lanes/integration/k-safe-negative214/manifest.json').read_text())
 label={int(k):v for k,v in accepted['native_to_dense'].items()}
 dense=parse_table(ROOT/'lanes/integration/k-safe-negative214/machine.tm')
 assert len(dense)==428 and label[74]==0 and label[84]==75 and label[254]==214
 for (q,b),(w,d,n) in table.items():assert dense[label[q],b]==(w,d,label[n])
 # Literal two-list step. Both sides read away from the head and trim terminal zeros.
 cps=packet['checkpoints'];assert len(cps)==456
 assert cps[0]=={'step':0,'q':74,'dense_q':0,'head':0,'l':'','r':''}
 state=(74,'','');head=0;total=0;maxsegment=0
 for old,new in zip(cps,cps[1:]):
  assert state==(old['q'],old['l'],old['r']) and head==old['head']
  assert all(set(side)<=set('01') and not side.endswith('0')for side in state[1:])
  count=new['step']-old['step'];assert 0<count<=128
  maxsegment=max(maxsegment,count)
  for _ in range(count):
   q,left,right=state
   read=right[0]if right else'0';tail=right[1:]if right else''
   write,go_right,nextq=table[q,read]
   if go_right:
    state=(nextq,(write+left).rstrip('0'),tail);head+=1
   else:
    nextread=left[0]if left else'0'
    state=(nextq,left[1:]if left else'',(nextread+write+tail).rstrip('0'));head-=1
   total+=1
  assert state==(new['q'],new['l'],new['r']),(new['step'],'zipper endpoint mismatch')
  assert head==new['head'] and new['dense_q']==label[new['q']]
  assert time.monotonic()-started<24,'24-second bound'
 assert total==58142 and cps[-1]['step']==58142
 # Read the original constant, independently build the ENTIRE sepsR file.
 startup=(ROOT/'lanes/bb196-lean-build/pa196/PA196/Startup/Data.lean').read_text(encoding='utf-8')
 found=re.search(r'def physicalFile : List Nat := (\[[0-9,]+\]) \+\+ List.replicate (\d+) (\d+)',startup)
 assert found
 physical=json.loads(found[1])+[int(found[3])]*int(found[2])
 source=json.loads((ROOT/'lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json').read_text())
 path,op,reg=source[25];assert (path,op,reg)==('100000','CD',8)
 assert len(path)<=48
 right=path+'0'*(48-len(path))+'1'+''.join('0'+'1'*(v+1)for v in physical)
 assert state==(84,'1',right) and head==-2
 assert physical==packet['target']['physical_file'] and len(physical)==35
 assert right==packet['target']['r'] and len(right)==147
 regs=(ROOT/'lanes/bb196-lean-build/pa196/M6/Source/PhysicalRegisters.lean').read_text(encoding='utf-8')
 regmap={int(k):int(v)for k,v in re.findall(r'\| (\d+) => (\d+)',regs)}
 default=int(re.search(r'\| _ => (\d+)',regs)[1])
 mapping=[regmap.get(n,default)for n in range(9)]
 assert mapping==[6,2,0,4,3,7,8,5,1]
 values=[physical[i]for i in mapping]
 assert values==[2,0,0,0,0,0,0,0,0]==packet['target']['logical_registers']
 assert 10<=len(physical)
 result={'status':'PASS_EXTERNAL_FINITE_TRACE_NOT_KERNEL_CHECKED','trace_sha256':digest(p),'checker_sha256':digest(Path(__file__)),'generator_sha256':digest(OUT/'generate_startup_trace.py'),'table_sha256':digest(ROOT/packet['table']),'native_lean_data_sha256':digest(OUT/'NativeTable.lean'),'steps':total,'segments':len(cps)-1,'max_segment_steps':maxsegment,'last_segment_steps':cps[-1]['step']-cps[-2]['step'],'all_native_rows_match_lean_data':True,'all_dense_native_rows_correspond':True,'independent_engine':'trimmed two-list zipper, explicit M6.Zip.step cases','generator_engine':'integer-indexed sparse tape; no shared stepping implementation','all_checkpoint_endpoints_match':True,'final_native_control':state[0],'final_dense_control':label[state[0]],'absolute_head':head,'full_physical_file':physical,'logical_registers':values,'source_control':25,'source_path':path,'source_site':[op,reg],'frame_parameter_n':0,'frame_header_span':48,'frame_padding':42,'left_length':len(state[1]),'right_length':len(state[2]),'ones':state[1].count('1')+state[2].count('1'),'seconds':time.monotonic()-started,'lean_compilation':False,'kernel_theorem':False}
 b=(json.dumps(result,indent=2)+'\n').encode();assert len(b)<3*1024*1024
 (OUT/'startup-trace-replay.json').write_bytes(b)
 print(json.dumps({k:result[k]for k in ('status','steps','segments','final_native_control','absolute_head','seconds')}))
if __name__=='__main__':main()
