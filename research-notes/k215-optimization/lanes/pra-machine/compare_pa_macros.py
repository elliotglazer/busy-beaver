from pathlib import Path
import sys,json
P=Path(__file__).parent
sys.path.insert(0,str(P.parent/'formula-encoding/pa196-backend'))
import baseline as pa
sys.path.insert(0,str(P.parent/'q-machine'))
import c0_driver as c0
import pra_iter12_emitter as e
out=[]
for name,old,new in [('a',c0.mac['a'],pa.mac['b']),('b',c0.mac['b'],pa.mac['a']),('c',c0.mac['c'],pa.mac['c']),('Z',c0.mac['Z'],pa.mac['Z']),('C',e.e.mac['I'],pa.mac['I'])]:
    out.append({'macro':name,'equal':old==new,'flat_equal':pa.flat(old)==pa.flat(new),'cfg_equal':pa.s.graph_intervals(pa.s.sites(old))==pa.s.graph_intervals(pa.s.sites(new)),'old':pa.s.metrics(old),'new':pa.s.metrics(new)})
print(json.dumps(out,indent=2))
