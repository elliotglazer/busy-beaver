"""Complete decoder contexts for the destructive-transfer208 source."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'nip_contexts.py').read_text()
code=code.replace("base[17,1]=(0,-1,127);region=ns['region']", "base[114,1]=(1,1,210);base[210,0]=(0,1,112);base[210,1]=(1,1,53);region=ns['region']|{210}")
code=code.replace('nip-return207-0','mp-transfer208')
code=code.replace('range(43228)','range(58616)')
code=code.replace('assert q==209 and tick==43227','assert q==74 and tick==58615')
code=code.replace('ns.update(base=base,cases=cases)','ns.update(base=base,cases=cases,region=region)')
code=code.replace('nip_complete_cases','transfer_complete_cases').replace('nip_startup_entries','transfer_startup_entries')
exec(compile(code,str(R/'nip_contexts.py'),'exec'),globals())
