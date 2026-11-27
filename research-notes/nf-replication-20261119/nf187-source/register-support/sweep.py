import itertools,json,sys,subprocess
from pathlib import Path
out=Path(__file__).resolve().parent
results=[]
for a,b in itertools.product("odcj",repeat=2):
    mode=a+b
    try:
        for args in [("support.py",mode),("context_pack.py","support"),("donor_trim.py","support","support-reuse")]:
            p=subprocess.run([sys.executable,"-B",str(out/args[0]),*args[1:]],capture_output=True,check=True)
        tab=(out/"support-reuse-trimmed.tm").read_bytes()
        n=(len(tab.splitlines())-1)//2
        if n<=189 and mode!="oo":
            (out/(mode+".tm")).write_bytes(tab)
            for suffix in ("sites.json","live.json"):(out/(mode+"."+suffix)).write_bytes((out/("support."+suffix)).read_bytes())
        results.append([mode,n])
    except subprocess.CalledProcessError as e:
        results.append([mode,"source/compiler rejected",e.stderr.decode(errors="replace")[-180:]])
print(results)
(out/"bounded-prices.json").write_text(json.dumps(results,indent=2)+"\n")
