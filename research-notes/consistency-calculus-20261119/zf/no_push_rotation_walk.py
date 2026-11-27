"""Bounded coordinated source rotations after deleting MP's zero push."""
from pathlib import Path
R=Path(__file__).resolve().parent
setup=(R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0]
setup=setup.replace('tree=s.tree(rows);cfg=',"base=dict(base);base[114,1]=(1,1,99);rows=json.loads((R/'mp-no-zero-push207.sites.json').read_text());tree=s.tree(rows);cfg=")
setup=setup.replace("R/'zf-source-sites.json'","R/'no-push-source-sites.json'")
ns={'__file__':str(R/'source_rotations.py')}
exec(compile(setup,'no_push_rotation_setup','exec'),ns)
code=(R/'coordinated_rotation_walk.py').read_text()
start=code.index("ns={'__file__':")
end=code.index("base,groups,s=")
code=code[:start]+code[end:]
code=code.replace("R/'coordinated-rotation-walk.json'","R/'no-push-coordinated-rotation-walk.json'")
exec(compile(code,str(R/'coordinated_rotation_walk.py'),'exec'),{'__file__':str(R/'coordinated_rotation_walk.py'),'ns':ns})
