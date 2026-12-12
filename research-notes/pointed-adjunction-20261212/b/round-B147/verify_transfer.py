"""Finite transfer check for a patched stride-three 147 donor machine.

Usage python -B verify_transfer.py replacement.tm donor-arithmetic-directory
"""
from hashlib import sha256
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from check_three import inspect,read

def main(table,src):
    donor=here.parents[1]/"efa/release147"
    word=(donor/"formula.txt").read_text().strip()
    assert sha256(word.encode()).hexdigest()=="a408f3e0327e2a1a77415a61474f799004a70f22f1f1181c571ef94a1a656b6c"
    raw=Path(table).read_bytes().replace(b"\r\n",b"\n")
    rec=inspect(raw,word,src)
    t=read(raw)
    n=len(t)//2
    assert n<147
    reached={0}
    for i in range(n):
        reached.update(j for (q,b),(w,d,j)in t.items() if q in reached)
    assert reached==set(range(n+1))
    assert [(q,b,w,d)for(q,b),(w,d,j)in t.items() if j==n]==[(71,0,0,-1)]
    assert rec['source_sites']==1725 and rec['logical_cases']==48
    assert rec['contexts']>=1725
    assert not rec['unused']
    print(json.dumps(rec,indent=2))
if __name__=="__main__":
    assert __debug__
    main(*sys.argv[1:])
