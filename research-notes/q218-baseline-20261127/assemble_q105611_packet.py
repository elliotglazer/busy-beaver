from pathlib import Path
import shutil,json,hashlib
BASE=Path(__file__).resolve().parent.parent
OUT=BASE/'q105611-b-sh-20261127'
OWN='q218-baseline-20261127'
FILES={
OWN:[
'q_ram_stack_compiler.mjs','q_ram_primitive_checks.mjs','q_ram_interpreter.mjs','q-ram-primitive-checks.json',
'q_verifier_ram_builder.py','q_verifier_ram.json','q_verifier_vm.json','check_q_verifier_lowering.mjs',
'q_ram_fixtures.json','q_vm_small_fixtures.json','q-verifier-lowering-checks.json',
'build_q_ordinary_search.mjs','q_ordinary_search.tm','q_ordinary_search.actions.json',
'q_ordinary_search.metadata.json','q_ordinary_search.entries.json',
'check_q_ordinary_physical.mjs','check_q_ordinary_physical_phase1.mjs',
'q-ordinary-physical-phase0.json','q-ordinary-physical-phase1.json',
'Q-ORDINARY-SEARCH-PROOF-v1.md','Q105611-SEGMENTED-BINDING.md',
'ordinary_q_gamma_codec.py','ORDINARY-CONSISTENCY-COMPARISON-AUDIT.md'],
'q218-interface-20261127':[
'SEGMENTED-CIRCUIT-HALTING.md','PRODUCTION-Q-SEGMENTED-BINDING.md',
'segmented_circuit_history.py','segmented_phase_circuit.py','check_segmented_phase_circuit.py',
'bind_production_q_diagram.py','production-q-diagram-binding.json',
'replay_production_q_cycles.mjs','production-q-cycle-replay.json'],
'q218-review-20261127':['ordinary_q_input_verifier.py','check_ordinary_q_input_verifier.py'],
'efa1988-20261127/backend':['stored.mjs','table.mjs','check-core.mjs'],
'efa1988-20261127/backend/research':['header.mjs'],
'z-champion-20261127/research':['HEADER-PROOF.md'],
'busy-beaver-release/research-notes/k215-optimization/lanes/logical-basis/bb195-metatheory':['ordinary-q-flat-verifier.py']}
OUT.mkdir(exist_ok=True)
for folder,files in FILES.items():
 for name in files:
  src=BASE/folder/name;dst=OUT/folder/name
  if not src.exists():raise FileNotFoundError(src)
  dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
manifest={'tableSha256':'7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590',
 'target':'B proves ordinary Con_Ggamma(Q) iff no generic segmented circuit halting diagram of the printed deterministic blank binary machine',
 'fullLiteralHistoryInB':False,'files':{}}
for p in sorted(OUT.rglob('*')):
 if p.is_file():manifest['files'][p.relative_to(OUT).as_posix()]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size}
(OUT/'SOURCE-MANIFEST.json').write_bytes((json.dumps(manifest,indent=2)+'\n').encode())
print(json.dumps({'packet':str(OUT),'files':len(manifest['files']),'bytes':sum(x['bytes'] for x in manifest['files'].values())}))
