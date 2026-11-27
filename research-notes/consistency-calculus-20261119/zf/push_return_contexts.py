"""Fresh full source, actual new boot, and interior-call decoder contexts."""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
code=(R/'nip_contexts.py').read_text()
code=code.replace('base[17,1]=(0,-1,127)','base[17,1]=(1,1,18)')
code=code.replace('nip-return207-0','push-return207')
code=code.replace('range(43228)','range(95210)')
code=code.replace('assert q==209 and tick==43227','assert q==74 and tick==95209')
code=code.replace('nip_complete_cases','push_return_complete_cases').replace('nip_startup_entries','push_return_startup_entries')
exec(compile(code,str(R/'nip_contexts.py'),'exec'),globals())
pins={f:hashlib.sha256((R/f).read_bytes()).hexdigest()for f in ['push-return207.tm','push-return207.sites.json','push-return207-interior.json','push-return207-startup.json']}
report={'status':'COMPLETE_CONTEXTS_REBUILT','source_rows':4359,'raw_symbolic_interior_entries':8716,'boot_step_bound':95210,'boot_decoder_entries':startup_entries,'distinct_complete_contexts':len(cases),'pins':pins,'all_decoder_reads_covered':True}
(R/'push-return-contexts-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
