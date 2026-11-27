import json
from pathlib import Path
out=Path(__file__).resolve().parent
s=json.loads((out.parents[1]/"nf-minus-scalar.sites.json").read_bytes())
assert s[743]==["101010010001101101","CI",1]
s[743][1:]=["CB",1]
# Normal entry via pc743 leads directly to pc746. No other predecessor of 744/745.
import sys
sys.path.insert(0,str(out.parent));import fused_source as f
g=f.commands(s)
assert g[743]==("J",746)
assert all(j not in (744,745) for i,c in enumerate(g) if i not in (744,745) for j in (c[2:4] if c[0]=="CD" else (c[-1],)))
for suffix,rs in [("sites",s),("live",[r for i,r in enumerate(s) if i not in (744,745)])]:
    (out/("onejump."+suffix+".json")).write_bytes((json.dumps(rs,separators=(",",":"))+"\n").encode())
