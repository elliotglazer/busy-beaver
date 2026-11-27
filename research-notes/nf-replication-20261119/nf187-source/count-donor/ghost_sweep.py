import sys,subprocess,itertools,random
from pathlib import Path
out=Path(__file__).resolve().parent
best=999
pool=list(itertools.product(range(5),range(6),range(5)))
random.Random(189).shuffle(pool)
for i,ds in enumerate(pool):
    m="".join(str(v) for v in ds)
    try:
        for args in [("vary.py",m),("context_pack.py","var"),("donor_trim.py","var","var-reuse")]:
            result=subprocess.run([sys.executable,"-B",str(out/args[0]),*args[1:]],capture_output=True,check=True)
    except subprocess.CalledProcessError:continue
    tab=(out/"var-reuse-trimmed.tm").read_bytes()
    n=(len(tab.splitlines())-1)//2
    if n<=best:
        best=n;name="ghost"+m
        for suff in ("sites.json","live.json"):(out/(name+"."+suff)).write_bytes((out/("var."+suff)).read_bytes())
        (out/(name+".tm")).write_bytes(tab)
        print(i,name,n,flush=True)
    if n<=187:break
