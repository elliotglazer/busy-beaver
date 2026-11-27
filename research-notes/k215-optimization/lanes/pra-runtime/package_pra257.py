"""Package checked PRA257 after exact native blank startup replay."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
import pra_pa_driver as a
H=Path(__file__).resolve().parent;L=H.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write_once(p,data):
 if p.exists():assert p.read_bytes()==data,p
 else:p.write_bytes(data)
def main():
 src=H/'pra-native-pa.sites.json';native=H/'native-pa-allocation/candidate.native.tm';runtimepath=native.parent/'runtime64.json';contractpath=H/'source-command-contract.json'
 assert sha(src)=='58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'
 assert sha(native)=='6da6877dc2b69c3de4dd42ee9ecd3b0a2329009360a4ce8dd34b04ffbc779b15'
 rt=json.loads(runtimepath.read_text());assert rt['status']=='PASS'and rt['cases_checked']==rt['expected_cases']==5844 and not rt['native_box_mismatches']
 assert rt['source_sha256']==sha(src)and rt['table_sha256']==sha(native)
 contract=json.loads(contractpath.read_text());assert contract['source_sha256']==sha(src)and contract['status']=='PASS_SOURCE_AND_COMMAND_CONTRACTS'
 raw=native.read_bytes();assert raw.startswith(b'#! start 74\n');T=a.e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
 labels=[74]+sorted({q for q,b in T}-{74});assert len(labels)==257 and 254 not in labels
 assert set(T)=={(q,b)for q in labels for b in(0,1)}and all(z in labels or z==254 for w,d,z in T.values())
 bootpath=L/'q-machine/pa-q-first-ax-bootstrap.json';boot=json.loads(bootpath.read_text())
 for key in boot['used_rows']:assert T[tuple(key)]==a.e.T[tuple(key)]
 q,h,tape,used=74,0,set(),set()
 for step in range(boot['steps']):
  assert q!=254;key=q,int(h in tape);used.add(key);w,d,q=T[key]
  if w:tape.add(h)
  else:tape.discard(h)
  h+=d
 relative=sorted(i-h for i in tape)
 assert q==84 and h==boot['head']and relative==boot['final_frame']['relative_ones']and sorted(used)==[tuple(x)for x in boot['used_rows']]
 rows=json.loads(src.read_text());bits=''.join(str(int(i in relative))for i in range(77));assert[i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
 mapping={q:i for i,q in enumerate(labels)};mapping[254]=257
 dense=''.join(f'{mapping[q]} {b} {w} {"R"if d==1 else"L"} {mapping[z]}\n'for q in labels for b in(0,1)for w,d,z in[T[q,b]]).encode()
 inverse={v:k for k,v in mapping.items()}
 for line in dense.decode().splitlines():
  q,b,w,d,z=line.split();assert T[inverse[int(q)],int(b)]==(int(w),1 if d=='R'else-1,inverse[int(z)])
 out=H/'pra257-native-pa';out.mkdir(exist_ok=True);write_once(out/'machine.native.tm',raw);write_once(out/'machine.tm',dense)
 result={'status':'RESEARCH_PRA12_SOURCE_RUNTIME_STARTUP_CHECKED','states':257,'symbols':2,'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':257,'initial_tape':'all zero','source':str(src),'source_sha256':sha(src),'source_metrics':a.s.metrics(a.s.tree(rows)),'native_table':str(out/'machine.native.tm'),'native_sha256':sha(out/'machine.native.tm'),'dense_table':str(out/'machine.tm'),'dense_sha256':sha(out/'machine.tm'),'dense_native_identity':True,'added_initializer_states':0,'frozen_PRA315_states':315,'state_saving':58,'source_contract':str(contractpath),'source_contract_sha256':sha(contractpath),'runtime':{'cases':5844,'base_gap':64,'arbitrary_additional_gap':True,'native_boxes_unchanged':True,'receipt':str(runtimepath),'receipt_sha256':sha(runtimepath)},'startup':{'steps':boot['steps'],'entry_ordinal':50,'gap':77,'complete_tape_head_state_and_rows_checked':True,'logical_registers':boot['final_frame']['logical_registers'],'physical_file':boot['final_frame']['physical_file'],'reference':str(bootpath),'reference_sha256':sha(bootpath)},'calibration':str(H/'native-pa-calibration.txt'),'calibration_sha256':sha(H/'native-pa-calibration.txt'),'reference_pins':a.pins,'scope':'Exact source recoding and conservative rho8/dummy extension of frozen12 Horn schemas, complete Python symbolic runtime and literal startup. PRA comparison remains external calibration; no new kernel or internal PA theorem.'}
 data=(json.dumps(result,indent=2)+'\n').encode();write_once(out/'artifact.json',data);write_once(H/'pra257-summary.json',data)
 print(json.dumps({k:result[k]for k in('status','states','state_saving','source_sha256','native_sha256','dense_sha256','startup')}))
if __name__=='__main__':main()
