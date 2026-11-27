from pathlib import Path
import hashlib,json,time
st=time.perf_counter();R=Path.cwd();O=Path(__file__).resolve().parent
P=R/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/literal-protocol-coverage/fulltr-growth-audit/blank-cut-composition'
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
expected={
 'blank-cut-composition-v1.txt':'f9fb25b3bdf8806f0cd393219908ad8f622a3fe05cc80baf7bb129cef082a8ad',
 'blank-cut-composition-v2.txt':'2935dde3f6ba801bb3155c1559662ab4cb5f4af9466739cc3cd3043655fff4b6',
 'handoff-v2.json':'ea1a24898a4fa453c1f1b59e73b5d9c84644c8589d1adcf4d3cbfa76ee636044',
 'source-pins-v2.json':'abb60d8c30cf79de031d77d9f3a3e1ce8e131bbcbc8de5a1c9a4b42c3cf003df',
 'blank-cut-v1-v2.diff':'c49a12fb8b42e4cf9fbda4fb7aed47c244fc5577e02523a2b9b0302f858625e2',
 'verifier-capacity-source-addendum-v1.txt':'3d6a24b7a49df52ca069f4bbd4d1f77d6d6623f08cf28cdc41d314a5b4b33607'}
for f,s in expected.items():assert h(P/f)==s,f
pins=json.loads((P/'source-pins-v2.json').read_text(encoding='utf-8'))
for k,v in pins.items():assert h(R/v['path'])==v['sha256'],k
prior={'review-note-v1.txt':'00a1a89a6dacf1597575f774a85b7af03e01e2e01c191a4326ab0245af86f1db',
 'check_review_v1.py':'5e5552ab2bdd70e4751cc9342901da44bceca3f2c290245c415b11b86b129921',
 'check-receipt-v1.json':'a0c9404c45af6a4aa1d9499d1a72d099a0cfdfb1b19734249bbf3b61e477c096'}
for f,s in prior.items():assert h(O/f)==s,f
a=(P/'blank-cut-composition-v1.txt').read_text(encoding='utf-8');c=(P/'blank-cut-composition-v2.txt').read_text(encoding='utf-8')
def physical(x):return x[x.index('\n2. '):x.index('\n8. Exact')]
assert physical(a)==physical(c)
# The Section1 source pins and title changed; equality of the whole preamble
# is intentionally not required. The mathematical physical block is exact.
for x in [a,c]:
 assert 'J_35(p) AND QRef(p) -> HFSHalt218' in x
 assert 'Valid218(z,n,w,Bpack,Wpack,r,n)' in x
 assert 'E9((n+w+v3+256)^8)' in x
controls=[]
for name,old,new in [('seam time','128704','128705'),('guard height','E9(','E8('),('terminal numeral','nthDef(218,qs,L)','nthDef(217,qs,L)'),('initial left','nthDef(0,ls,0)','nthDef(1,ls,0)')]:
 damaged=physical(c).replace(old,new,1)
 assert damaged!=physical(a),name
 controls.append(name)
res={'status':'PASS_V2_PHYSICAL_SOURCE_IDENTITY_AND_PIN_UPDATE','candidate_sha256':expected['blank-cut-composition-v2.txt'],'checker_sha256':h(Path(__file__)),
 'source_pins_checked':len(pins),'unchanged_scope':'Entire sections2 through7, byte-for-byte after UTF-8 decoding; physical proof review remains applicable.',
 'preserved_v1_review_pins':prior,'negative_controls':controls,'seconds':time.perf_counter()-st,
 'separate_scope':'Detailed frozen-Omega1 cut and concrete verifier audit is by q_gamma2_producer. This checker does not prove that mathematics.',
 'new_tm_steps':0,'proof_replays':0,'builds':0}
(O/'check-receipt-v2.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'status':res['status'],'seconds':res['seconds'],'receipt_sha256':h(O/'check-receipt-v2.json')}))
