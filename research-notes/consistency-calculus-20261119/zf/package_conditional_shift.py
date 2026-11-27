"""Bind the finite conditional-transfer experiments to their actual files."""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
stems=[
 'conditional-shift-before-clear-56-215',
 'conditional-shift-weak-before-clear-210',
 'conditional-shift-reuse-inc-209',
 'conditional-shift-reassociate-generic-210',
 'conditional-shift-cache-before-clear-212',
 'conditional-shift-mod4-sixzero-218',
 'conditional-shift-reuse-dec-209',
 'conditional-shift-reuse-both-208',
 'conditional-shift-reassociate-native12-209',
 'conditional-shift-reassociate-native58-209',
 'conditional-shift-cache-before-clear-211',
 'conditional-shift-mod4-sixzero-217',
]
records=[]
for stem in stems:
 rp=R/(stem+'-receipt.json');r=json.loads(rp.read_text())
 p=json.loads((R/(stem+'-physical.json')).read_text())
 th=hashlib.sha256((R/(stem+'.tm')).read_bytes()).hexdigest()
 sh=hashlib.sha256((R/(stem+'.sites.json')).read_bytes()).hexdigest()
 assert th==p['candidate_sha256']==r['table_sha256']
 assert sh==p['source_sha256']==r['source_sha256']
 status='REJECTED_BLANK_HALT'if p['runtime']['status']=='PASS'and p['startup']['halted']else'REJECTED_SYMBOLIC_RUNTIME'
 r.update(status=status,full_runtime=p['runtime'],blank_startup=p['startup'])
 rp.write_text(json.dumps(r,indent=2)+'\n')
 records.append({'stem':stem,'states':r['working_states'],'status':status,'table_sha256':th,'source_sha256':sh,'runtime':p['runtime'],'startup':p['startup']})
out={'status':'NO_ACCEPTED_MACHINE','qualified_states_unchanged':207,'minimum_full_runtime_passing_states':209,'results':records,'source_shape_census':'conditional-mod4-shapes.json','excluded_stale_stem':'conditional-shift-mod4-219','live_handles':[]}
(R/'conditional-shift-validation.json').write_text(json.dumps(out,indent=2)+'\n')
rp=R/'receipt.json';r=json.loads(rp.read_text());r['latest_conditional_transfer_experiment']='conditional-shift-validation.json';r['latest_conditional_transfer_note']='CONDITIONAL-SHIFT.md';r['latest_conditional_transfer_qualified']=False
for f in r.get('files',[]):
 if f['path']=='REPORT.md':
  b=(R/'REPORT.md').read_bytes();f.update(sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
rp.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'bound_results':len(records),'qualified_states':207,'minimum_full_runtime_passing_states':209,'all_rejected':True}))
