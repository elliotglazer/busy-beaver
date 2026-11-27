"""Package EFA308 with one exact candidate-specific blank-startup replay."""
from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;L=HERE.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write_once(p,data):
 if p.exists():assert p.read_bytes()==data,p
 else:p.write_bytes(data)
def main():
 source=HERE/'row-first/first-10-open-bad-fragment.sites.json';native=HERE/'row-first/allocation/candidate.native.tm'
 runtimefile=native.parent/'runtime64.json';contractfile=HERE/'row-first/reordered-source-contract.json'
 assert sha(source)=='4ba97fe587cc2e52759f8763a62d4fa7b5b6433758e1c230d72c04a2bf11566b'
 assert sha(native)=='4d107e8abd5689f6a40de9b2b7f34abf0ba5c3ab245286296895b7ed6e1ebc46'
 runtime=json.loads(runtimefile.read_text());contract=json.loads(contractfile.read_text())
 assert runtime['status']=='RUNTIME_ONLY_PASS' and runtime['cases_checked']==runtime['expected_cases']==9058 and not runtime['failures'] and not runtime['native_box_mismatches']
 assert runtime['source_sha256']==sha(source) and runtime['table_sha256']==sha(native) and runtime['frame_padding']==64
 assert contract['source_sha256']==sha(source) and contract['symbolic_word_checks']==27 and contract['stack_heads']==21
 prior=HERE/'efa311-summary.json';priorhash=sha(prior);old=json.loads(prior.read_text());assert old['states']==311
 raw=native.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));labels=[74]+sorted({q for q,b in T}-{74})
 assert len(labels)==308 and 254 not in labels and set(T)=={(q,b)for q in labels for b in(0,1)}
 bootfile=L/'q-machine/pa-q-first-ax-bootstrap.json';boot=json.loads(bootfile.read_text());rows=json.loads(source.read_text())
 assert sha(bootfile)=='12988a9a5a74226e5a73f391906aad573ca303518e02e6e77aca6eacff3b2b2a'
 for key in boot['used_rows']:assert T[tuple(key)]==e.T[tuple(key)]
 path=rows[50][0];gap=77;physical=boot['final_frame']['physical_file']
 right=[int(x)for x in path]+[0]*(gap-len(path))+[1]
 for v in physical:right += [0]+[1]*(v+1)
 expected=set(boot['final_frame']['left'])|{i for i,bit in enumerate(right)if bit}
 assert sorted(expected)==boot['final_frame']['relative_ones']
 q,head,tape,used=74,0,set(),set()
 for step in range(boot['steps']):
  assert q!=254;key=q,int(head in tape);used.add(key);write,d,q=T[key]
  if write:tape.add(head)
  else:tape.discard(head)
  head+=d
 relative=sorted(i-head for i in tape)
 assert q==84 and head==boot['head']==-2 and relative==sorted(expected)
 assert sorted(used)==[tuple(x)for x in boot['used_rows']]
 bits=''.join(str(int(i in expected))for i in range(gap))
 assert [i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
 mapping={q:i for i,q in enumerate(labels)};mapping[254]=308;inverse={v:k for k,v in mapping.items()}
 dense=''.join(f'{mapping[q]} {b} {w} {"R"if d==1 else"L"} {mapping[z]}\n'for q in labels for b in(0,1)for w,d,z in[T[q,b]]).encode()
 for line in dense.decode().splitlines():
  q,b,w,d,z=line.split();assert T[inverse[int(q)],int(b)]==(int(w),1 if d=='R'else-1,inverse[int(z)])
 reachable={74};queue=[74]
 for q in queue:
  for b in(0,1):
   z=T[q,b][2]
   if z!=254 and z not in reachable:reachable.add(z);queue.append(z)
 assert reachable==set(labels)
 out=HERE/'efa308-native-pa';out.mkdir(exist_ok=True)
 write_once(out/'machine.native.tm',raw);write_once(out/'machine.tm',dense);write_once(out/'source.sites.json',source.read_bytes())
 frame=dict(boot['final_frame']);frame['path']=path;frame['op']=rows[50][1:];frame['relative_ones']=relative
 startup={'status':'EXACT_CANDIDATE_STARTUP_PASS','source_sha256':sha(source),'native_sha256':sha(native),'steps':128704,'native_root':84,'head':head,'source_ordinal':50,'candidate_source_path':path,'gap_marker':77,'complete_frame':frame,'source_path_full_tape_reconstruction':True,'reference_path':boot['final_frame']['path'],'reference_sha256':sha(bootfile),'used_rows':sorted(used)}
 write_once(out/'startup.json',(json.dumps(startup,indent=2)+'\n').encode())
 result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'RESEARCH_EFA20_SOURCE_RUNTIME_STARTUP_CHECKED','states':308,'reachable_states':308,'rows':616,'symbols':2,'native_start':74,'native_halt':254,'dense_start':0,'dense_halt':308,'initial_tape':'all zero','source':str(source),'source_sha256':sha(source),'source_metrics':e.s.metrics(e.s.tree(rows)),'native_table':str(out/'machine.native.tm'),'native_sha256':sha(out/'machine.native.tm'),'dense_table':str(out/'machine.tm'),'dense_sha256':sha(out/'machine.tm'),'dense_native_identity':True,'source_contract':str(contractfile),'source_contract_sha256':sha(contractfile),'runtime':{'receipt':str(runtimefile),'receipt_sha256':sha(runtimefile),'cases':9058,'base_gap':64,'arbitrary_additional_gap':True,'arbitrary_valid_spare_tail':True,'native_boxes_unchanged':True},'startup':{'receipt':str(out/'startup.json'),'receipt_sha256':sha(out/'startup.json'),'steps':128704,'source_ordinal':50,'candidate_source_path':path,'gap_marker':77,'native_root':84,'head':head,'complete_tape_and_used_rows_checked':True},'frozen20_schema_sha256':sha(L/'efa-machine/efa-sum-formulas.json'),'schema_emission_order':contract['emission_order_original_zero_based_rows'],'stack_heads':21,'falsity_bridge':7324,'machine_goal':1,'prior_candidate_states':311,'state_saving':3,'prior311_summary_sha256':priorhash,'calibration_note':'All20 original Horn schemas and bridge retained. Removed unused rho8 output and placed old row10 first. AX/MP completeness uses inverse selector map; least-Horn valuation proves all-command soundness without rho8/K/S. Original full EFA calibration is unchanged.','scope':'Research source/CFG/command, Python symbolic runtime and literal candidate-specific blank startup evidence. No new kernel theorem, internal PA certificate or independent reproof of full EFA calibration.'}
 data=(json.dumps(result,indent=2)+'\n').encode();write_once(out/'artifact.json',data);write_once(HERE/'efa308-summary.json',data)
 assert sha(prior)==priorhash
 print(json.dumps({k:result[k]for k in('status','states','state_saving','source_sha256','native_sha256','dense_sha256','startup')},indent=2))
if __name__=='__main__':main()
