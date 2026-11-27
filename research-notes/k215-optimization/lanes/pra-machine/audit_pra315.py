"""Final artifact identity and exact dense initialization check for PRA315."""
from pathlib import Path
import hashlib,json
from blank_initializer import read_table
ROOT=Path(__file__).parent
D=ROOT/'pra315-native-stack'
I=json.loads((D/'initializer.json').read_text())
R=json.loads((D/'runtime64.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert R['status']=='PASS' and not R['failures'] and R['cases_checked']==R['expected_cases']==5123
assert sha(Path(R['table']))==R['table_sha256']==I['native_sha256']
assert sha(Path(I['input_path']))==I['input_sha256']
assert sha(Path(R['source']))==R['source_sha256']
assert sha(D/'machine.tm')==I['dense_sha256']
assert sha(D/'machine.native.tm')==I['native_sha256']
native=read_table(D/'machine.native.tm');dense=read_table(D/'machine.tm')
qs={q for q,b in native};labels=[I['native_start']]+sorted(qs-{I['native_start']})
convert={q:i for i,q in enumerate(labels)};convert[254]=len(labels)
assert len(labels)==315 and len(dense)==630
kernel=read_table(Path(I['input_path']))
assert all(native[k]==v for k,v in kernel.items())
C=json.loads((ROOT/'pra-pa-padded-native.json').read_text())
assert R['source_sha256']==C['source_sha256']
assert C['status']=='EXACT_STUTTERING_FULL_CFG_EQUIVALENCE' and C['inserted_identity_blocks']==4
assert C['old_source_sha256']==sha(ROOT/'pra-pa-native-vars.sites.json')
X=json.loads((D/'prefix.json').read_text())
assert X['status']=='PASS_EXACT_PREFIX_BINDING' and X['table_sha256']==I['native_sha256']
assert all(n in range(316) for w,d,n in dense.values())
assert set(dense)=={(q,b)for q in range(315)for b in(0,1)}
for(q,b),(w,d,t)in native.items():assert dense[convert[q],b]==(w,d,convert[t])

def start(table):
    q=0;head=0;tape=set()
    for _ in range(I['initialization_steps']):
        w,d,q=table[q,int(head in tape)]
        if w:tape.add(head)
        else:tape.discard(head)
        head+=d
    return q,head,sorted(tape)
expected=(convert[84],0,I['one_cells'])
assert start(dense)==expected
# A wrong final return direction is rejected by the complete frame check.
q=0;head=0;tape=set();last=None
for _ in range(I['initialization_steps']):
    last=(q,int(head in tape));w,d,q=dense[last]
    if w:tape.add(head)
    else:tape.discard(head)
    head+=d
broken=dict(dense);w,d,t=broken[last];broken[last]=(w,-d,t)
assert start(broken)!=expected
out={'status':'PASS_ARTIFACT_AND_INITIALIZER_AUDIT','states':315,'rows':630,
     'start':0,'halt':315,'alphabet':[0,1],'moves':['L','R'],
     'table_sha256':sha(D/'machine.tm'),'source_sha256':R['source_sha256'],
     'symbolic_runtime_cases':5123,'frame_gap':64,'exact_blank_initialization_steps':2712,
     'dense_native_conjugacy':True,'negative_initializer_control_rejected':True,
     'formalization_status':'No new kernel certificate; written PRA equivalence and Python symbolic runtime evidence',
     'open_obligations':['formal arithmetic presentation equivalence','formal proof of candidate-specific source/runtime calibration']}
(D/'audit.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out,indent=2))




