"""Rebuild physical source roles after the semantic MP-zero-push deletion."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'source_rotations.py').read_text()
code=code.replace('tree=s.tree(rows);cfg=',"base=dict(base);base[114,1]=(1,1,99);rows=json.loads((R/'mp-no-zero-push207.sites.json').read_text());tree=s.tree(rows);cfg=")
code=code.replace("R/'zf-source-sites.json'","R/'no-push-source-sites.json'")
code=code.replace("R/'source-rotation-receipt.json'","R/'no-push-source-rotation-receipt.json'")
code=code.replace("ident=f'rotation-","ident=f'no-push-rotation-")
exec(compile(code,str(R/'source_rotations.py'),'exec'),globals())
