"""Price source rotations enabled by replacing CC3 with a closed Push."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'source_rotations.py').read_text()
code=code.replace('tree=s.tree(rows);cfg=',"base=dict(base);base[17,1]=(1,1,18);rows=json.loads((R/'push-return207.sites.json').read_text());tree=s.tree(rows);cfg=")
code=code.replace("R/'zf-source-sites.json'","R/'push-return-source-sites.json'")
code=code.replace("R/'source-rotation-receipt.json'","R/'push-return-source-rotation-receipt.json'")
code=code.replace("ident=f'rotation-","ident=f'push-return-rotation-")
exec(compile(code,str(R/'source_rotations.py'),'exec'),globals())
