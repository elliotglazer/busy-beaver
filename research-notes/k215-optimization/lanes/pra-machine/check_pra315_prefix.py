"""Exact decoder-prefix binding for the repaired complete PRA315 table."""
from pathlib import Path
import json,hashlib
from blank_initializer import read_table
P=Path(__file__).parent;D=P/'pra315-native-stack'
T=read_table(D/'machine.native.tm');expected=json.loads((P/'pa-padded-native-allocated3/prefix-map.json').read_text())
count=0;maximum=0
for prefix,want in expected.items():
    tape={-1:1,**{i:int(v)for i,v in enumerate(prefix)}};before=dict(tape);head=0;q=84
    for steps in range(10000):
        if head==len(prefix):break
        assert head in tape
        w,d,q=T[q,tape[head]];tape[head]=w;head+=d
    else:raise AssertionError(('prefix timeout',prefix))
    assert head==len(prefix) and tape==before and q==want,(prefix,q,want)
    count+=1;maximum=max(maximum,steps)
result={'status':'PASS_EXACT_PREFIX_BINDING','prefixes':count,'maximum_steps':maximum,'table_sha256':hashlib.sha256((D/'machine.native.tm').read_bytes()).hexdigest(),'source_sha256':hashlib.sha256((P/'pra-pa-padded-native.sites.json').read_bytes()).hexdigest(),'scope':'Every internal source prefix preserves tape and reaches the allocation-bound state. Primitive leaf effects checked by full runtime replay.'}
(D/'prefix.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))

