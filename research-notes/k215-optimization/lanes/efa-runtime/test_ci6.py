from pathlib import Path
import sys,json
LANES=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(LANES/'formula-encoding/pa196-backend'))
import baseline as p
src=LANES/'efa-runtime/allocation-ci6/candidate.native.tm'
T=p.b.read_table(src.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
for k,v in list(T.items()):
 if v==(1,1,13):T[k]=(0,1,13)
out=LANES/'efa-runtime/ci6-writezero.native.tm'
out.write_bytes(p.b.table_bytes(T,start=74))
