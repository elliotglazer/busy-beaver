"""Negative tests for the finite ZF replay. All mutations are in memory."""
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

root = Path(__file__).resolve().parent
c = run_path(str(root / "check_zf149.py"))
read = lambda name: (root / name).read_bytes().replace(b"\r\n", b"\n")
tr,n = c["table"](read("machine.tm"))
layout = read("selected.layout")
program = c["rows"]()
cut = c["CURRENT"]

def reject(name, f, *args):
    try:
        f(*args)
    except AssertionError:
        print("Rejected", name)
        return
    raise AssertionError("corruption accepted: " + name)

def replay(prog, limit=351):
    return c["check_routes"](tr, n, c["assemble"](prog), cut, limit)

assert replay(program)["phases"] == 3091
c["structure"](tr,layout,None)
for q,b in [(117,0),(63,1),(61,1),(40,0)]:
    w,dx,nxt = tr[q,b]
    alt = dict(tr)
    alt[q,b] = 1-w,dx,nxt
    reject("write at port %s/%s"%(q,b),c["structure"],alt,layout,None)
reject("header cut one move early",c["blank"],tr,(cut[0]-1,*cut[1:]))
reject("phase budget 350",replay,program,350)
letters = list(program)
letters[0] = letters[0].translate(str.maketrans("AB","BA"))
reject("interchanged parameters without reassembly",replay,letters)
letters = list(program)
letters[1],letters[2] = letters[2],letters[1]
reject("permuted rows without reassembly",replay,letters)
