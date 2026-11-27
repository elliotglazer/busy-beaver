"""Final immutable input/diff check for the independently read conventional proof."""
from pathlib import Path
import hashlib,json,difflib,time
ROOT=Path(__file__).resolve().parents[6]
OUT=Path(__file__).resolve().parent
D='lanes/integration/pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/'
BODY='lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/'
PINS={
 D+'site50-persistent-enumerator-v1.txt':'3a501a10198311263799dfbaa62ccb478f598ce92f4e435c913c7dcba3bfe6a8',
 D+'site50-persistent-enumerator-v2.txt':'4a2d2c0dcf64b5ee62d71351f4577f0385be7dc5b772e40c6a7754c2a52776f2',
 D+'site50-v1-to-v2.diff':'746e10911e2b0f1d4794b7080dd776d484456397efdeb992f24204d4bd972dab',
 D+'check_source_alignment_v2.py':'47fc15694c045a29e33597dda2f07c37b9e62b44bff7d4d9dc145253ec9f5ca9',
 D+'source-alignment-check-v2.json':'ae428c057e0dceaf08e97a86d284964aebf7990becfc4ccf442fa5a90d36a01b',
 D+'handoff-v2.json':'a44e3df055f4fd309a6891b7ab87ba664e14c065023feb2105c9667603a4ba34',
 BODY+'source-command-execution-proof-v1.txt':'8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 start=time.perf_counter()
 for path,pin in PINS.items():
  p=ROOT/path;assert p.stat().st_size<3*1024*1024 and sha(p)==pin,path
 a=(ROOT/(D+'site50-persistent-enumerator-v1.txt')).read_text().splitlines(True)
 b=(ROOT/(D+'site50-persistent-enumerator-v2.txt')).read_text().splitlines(True)
 delta=''.join(difflib.unified_diff(a,b,fromfile='site50-persistent-enumerator-v1.txt',tofile='site50-persistent-enumerator-v2.txt'))
 assert delta==(ROOT/(D+'site50-v1-to-v2.diff')).read_text()
 receipt=json.loads((ROOT/(D+'source-alignment-check-v2.json')).read_text())
 for path,pin in receipt['inputs'].items():assert sha(ROOT/path)==pin,path
 assert receipt['initial_logical']==[4]+[0]*8 and receipt['initial_physical_length']==66
 assert receipt['startup_AX_body_executed'] is False and receipt['full_previous_candidate_execution'] is False
 independent=json.loads((OUT/'source-intake-v2.json').read_text())
 for path,pin in independent['pins'].items():assert sha(ROOT/path)==pin,path
 assert independent['selected_edges']['0']==['dec',5,4,1]
 assert independent['selected_edges']['4']==['dec',6,10,5]
 assert independent['selected_edges']['10']==['halt']
 own=['review-v2.txt','independent-intake.txt','check_source_intake_v2.py','source-intake-v2.json','check_final_pins.py']
 files={n:{'sha256':sha(OUT/n),'bytes':(OUT/n).stat().st_size} for n in own}
 data={'status':'PASS_EXACT_ENUMERATOR_V2_SOURCE_REVIEW','scope':'Conventional forward native-refutation to exact site50 source halting with PR histories; no kernel or literal-machine conclusion','target_and_dependency_pins':PINS,'producer_input_pins_checked':len(receipt['inputs']),'independent_source_input_pins_checked':len(independent['pins']),'exact_diff_regenerated':True,'producer_helpers_executed':False,'source_or_TM_trace_replayed':False,'body_macro_audit':'Separately assigned to gamma0; not replaced by this enumerator review','files':files,'seconds':time.perf_counter()-start}
 dest=OUT/'final-pin-check.json'
 if dest.exists():
  saved=json.loads(dest.read_text());saved.pop('seconds');cmp=dict(data);cmp.pop('seconds');assert saved==cmp
 else:dest.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
 print(json.dumps({'pass':True,'seconds':data['seconds'],'review_sha256':files['review-v2.txt']['sha256'],'checker_sha256':files['check_final_pins.py']['sha256'],'receipt_sha256':sha(dest)}))
if __name__=='__main__':main()
