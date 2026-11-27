from pathlib import Path
import hashlib,json
H=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
x={'machine':'EFA1922','source_presentation':'Frozen ordinary EFA1, unrestricted first-order proofs','source_spec_sha256':sha(H/'source/spec.json'),'ordinary_baseline':{'commit':'180d3135023ff7c37a17a0c6690cbe4a75209190','tag':'efa9840-efa-v1.0','manifest_sha256':'b2940d750695269fd99f0892c2b67b27cf30eb16e12ef6bf5391190c0f857bf4'},'previous_frozen_machine':{'machine':'EFA1988','manifest_sha256':'dfd51e3f8b4c781926aad96bd6f63b1f65c356653582b1bd0f498abf2887c525'},'table_sha256':sha(H/'efa1922.tm'),'compiler_sha256':sha(H/'bytecode.mjs'),'paper_sha256':sha(H/'efa1922.tex'),'loader_origin':'Z dense initializer; same code as EFA1988 with no source mutation','loader_sha256':sha(H/'loader.mjs'),'ordinary_proof_files':{p.relative_to(H).as_posix():sha(p) for p in (H/'ordinary-proof').iterdir() if p.is_file()},'notes':'New fixed-goal ROM prefix, six phrase macros, width8. Same61 true clause records; bootstrap is not a selectable rule.'}
(H/'PROVENANCE.json').write_text(json.dumps(x,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps(x,indent=2))