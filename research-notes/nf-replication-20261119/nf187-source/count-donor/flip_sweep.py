import sys,itertools,subprocess,shutil
from pathlib import Path
out=Path(__file__).resolve().parent
options=[["86"],["76"],["76","61"],*[ [k+"-"+str(i)] for k in ["76","61"] for i in range(11)]]
best=999
for opts in options:
    try:
        for args in [("commute.py",*opts),("context_pack.py","flip"),("donor_trim.py","flip","flip-reuse")]:
            p=subprocess.run([sys.executable,"-B",str(out/args[0]),*args[1:]],capture_output=True,check=True)
    except subprocess.CalledProcessError:continue
    src=(out/"flip.sites.json").read_bytes()
    if src==(out.parents[1]/"nf-minus-scalar.sites.json").read_bytes():continue
    tab=(out/"flip-reuse-trimmed.tm").read_bytes();n=(len(tab.splitlines())-1)//2
    if n<=best:
        best=n;tag="commute"+"_".join(opts)
        (out/(tag+".tm")).write_bytes(tab);(out/(tag+".sites.json")).write_bytes(src)
        print(tag,n,flush=True)
    if n<=187:break
