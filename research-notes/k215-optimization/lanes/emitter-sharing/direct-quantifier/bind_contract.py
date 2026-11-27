from pathlib import Path
import json,hashlib,datetime
H=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
p=H/'direct-quantifier/result.json';r=json.loads(p.read_text());q=H.parent/'pra-machine/k-direct-q31-contract.txt'
r['uniform_contract']={'path':str(q),'sha256':hashlib.sha256(q.read_bytes()).hexdigest(),'level':'Conventional loop-invariant proof, not kernel checked'}
r['decision']='No allocation: +12 DAG nodes and zero8 despite504 fewer primitive instructions. One exact closed-macro price only.'
p.write_text(json.dumps(r,indent=2)+'\n')
log=H.parent.parent/'research/emitter-sharing.txt'
with log.open('a',encoding='utf-8') as f:
 f.write('\n'+datetime.datetime.now(datetime.timezone.utc).isoformat()+' Direct-Q31 single price negative\n')
 f.write('All21 closed binder-push/Q pairs in the AX formula emitter replaced by direct31-op constructors. 4363->3859 leaves,196->208 DAG, zero6->8. All3208 outside CFG rows, every old constructor boundary, unique emitter entry497->503, and full old-word/CFG back-expansion checked. k_schema supplied uniform clean-scratch loop proof. No allocation; independent source audit assigned physical_folds. Original K214 unchanged.\n')
