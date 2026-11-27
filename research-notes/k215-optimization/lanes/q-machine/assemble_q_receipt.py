"""Bind explicit startup and complete symbolic runtime evidence to literal Q316."""
from pathlib import Path
import json,hashlib
R=Path(__file__).parent
runtime=json.loads((R/'pa-allocated-padded2/repaired-runtime.json').read_text())
init=json.loads((R/'q-explicit-start/initializer.json').read_text())
source=json.loads((R/'q-pa-source.json').read_text())
axioms=json.loads((R/'q-driver-check.json').read_text())
assert runtime['cases_checked']==runtime['expected_cases']==4226
assert not runtime['native_box_mismatches']
assert len(runtime['failures'])==1 and runtime['failures'][0]['phase']=='startup'
assert init['status']=='PASS_EXACT_BLANK_INITIALIZER' and init['input_rows_unchanged']
assert init['input_sha256']==runtime['table_sha256']
assert source['source_sha256']==runtime['source_sha256']
assert axioms['status']=='PASS'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for file,key in [('machine.native.tm','native_sha256'),('machine.tm','dense_sha256')]:assert sha(R/'q-explicit-start'/file)==init[key]
report={
 'status':'LITERAL_Q316_CANDIDATE_WITH_COMPOSED_RUNTIME_EVIDENCE',
 'states':init['states'],'alphabet':2,'blank_start':True,
 'dense_table':'q-explicit-start/machine.tm','dense_table_sha256':init['dense_sha256'],
 'native_table':'q-explicit-start/machine.native.tm','native_table_sha256':init['native_sha256'],
 'source':'q-pa-source.sites.json','source_sha256':source['source_sha256'],
 'runtime_cases':runtime['cases_checked'],'runtime_expected_cases':runtime['expected_cases'],
 'runtime_scope':'All source sites and both decrement branches, arbitrary gap/file represented symbolically; Python translation of pinned M6 executor. Not a kernel proof.',
 'startup':'New explicit 77-state initializer replaces failed inherited startup; exact full tape checked in146steps.',
 'start_logical_registers':init['logical_registers'],
 'old_runtime_startup_failure_disposition':'Superseded by the explicit initializer. It is retained in the old receipt, not counted as passing.',
 'calculus':'11 families:7 arithmetic+common-origin equality+2 application congruences+dominated classical rho8; truth+MP; goal7.',
 'theory_target':'Standard seven-axiom Robinson arithmetic Q in classical first-order logic with equality.',
 'mathematical_calibration':'Ground quotient and countable applicative expansion described in research/q-machine.txt; conventional proof, not kernel checked or internal PA proof.',
 'open_obligations':['Independently review the full conventional Q/calculus/source correctness argument.',
 'Freeze and replay the inherited dominated-rho8 certificate and source helper proof dependencies.',
 'Kernel verification of new table/source endpoint, if required for a formal record claim.',
 'Optimize the deliberately conservative initializer and decoder.'],
 'evidence_pins':{str(p.relative_to(R)):sha(p)for p in [R/'q-driver-check.json',R/'q-pa-source.json',R/'pa-allocated-padded2/repaired-runtime.json',R/'q-explicit-start/initializer.json']}}
(R/'q316-summary.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k]for k in ['status','states','runtime_cases','dense_table_sha256']}))
