from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parent
original=(root/'ax-implicit-mp.tm').read_text().splitlines()
assert original[199]=='99 1 0 L 2'
original[199]='99 1 1 R 10'
s='\n'.join(original)+'\n'
(root/'cold-selector206.tm').write_bytes(s.encode())
old=json.loads((root/'ax-implicit-mp-receipt.json').read_text());old['sha256']=hashlib.sha256(s.encode()).hexdigest()
old['edit']=[99,1,[0,-1,2],[1,1,10]]
(root/'cold-selector206-receipt.json').write_text(json.dumps(old,indent=2))
(root/'cold-selector206.sites.json').write_bytes((root/'ax-implicit-mp.sites.json').read_bytes())
for tool,inputStem in [('implicit_boot.py','ax-implicit-mp'),('implicit_physical.py','ax-implicit-mp')]:
    prog=(root/tool).read_text(encoding='utf-8-sig').replace(inputStem,'cold-selector206').replace('implicit-boot-search.json','cold-selector206-boot.json')
    if tool=='implicit_boot.py':prog=prog.replace('range(n)]','[0]]').replace('limit=150000','limit=1000000')
    exec(compile(prog,tool,'exec'),{'__file__':str(root/tool)})

