from dag_ui_printer import *
from pathlib import Path
import json
b=8;t=q.Var(b)
A=q.All(9,q.Imp(q.Eq(q.Mul(t,q.Var(9)),q.Z),q.F))
V=q.Eq(q.Succ(t),q.Succ(q.Z))
D=q.All(b,q.Eq(t,t))
rs=print_elimination(b,V,A,D)
fields=q.proof_fields(rs)
q.check_fields(fields,require_refutation=False)
# The full ordinary wire format can be large; hashing here avoids persisting
# a separate proof file. Code generation is bounded by the reported field size.
import hashlib
bits="1"+q.gamma(len(fields)+1)+"".join(q.gamma(k+1) for k in fields)
h=hashlib.sha256(bits.encode("ascii")).hexdigest()
r={"valid_ordinary_rows":len(rs),"fields":len(fields),"G_bits":len(bits),"bitstring_ascii_sha256":h}
print(json.dumps(r))
(Path(__file__).parent/"dag-ui-printer-check.json").write_text(json.dumps(r,indent=2)+"\n")
