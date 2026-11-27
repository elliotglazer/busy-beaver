"""Fresh full-source contexts for the no-zero-push ZF207 command variant."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'nip_contexts.py').read_text()
code=code.replace("base[17,1]=(0,-1,127)","base[114,1]=(1,1,99)")
code=code.replace('nip-return207-0','mp-no-zero-push207')
code=code.replace('range(43228)','range(58616)')
code=code.replace('assert q==209 and tick==43227','assert q==74 and tick==58615')
code=code.replace('nip_complete_cases','no_push_complete_cases').replace('nip_startup_entries','no_push_startup_entries')
exec(compile(code,str(R/'nip_contexts.py'),'exec'),globals())
