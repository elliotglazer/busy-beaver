import itertools,json,sys,subprocess
from pathlib import Path
import alternate as v
out=v.out
# Each retained stream pushes exactly one fixed derivable formula 0,1 or2.
# Treat X as the common ap/eqn numerical constructor.
seen=set();pool=[]
for n in (1,2,3):
 for ix in itertools.combinations(range(len(v.tokens)),n):
    word="".join(v.tokens[i] for i in ix)
    if word not in ("Z","ZP","ZPP","ZZX"):continue
    rs=v.generate(ix)
    if not rs:continue
    blob=(json.dumps(rs,separators=(",",":"))+"\n").encode()
    if blob in seen:continue
    seen.add(blob)
    pure=len({(p[-6:],k,x) for p,k,x in rs})
    pool.append((pure,n,ix,blob))
print("pool",len(pool),flush=True)
best=999
for i,(_,n,ix,blob) in enumerate(sorted(pool)):
    (out/"alt.sites.json").write_bytes(blob)
    try:
        p=subprocess.run([sys.executable,"-B",str(out/"context_pack.py"),"alt"],check=True,stdout=subprocess.PIPE,text=True)
        p=subprocess.run([sys.executable,"-B",str(out/"donor_trim.py"),"alt","alt-reuse"],check=True,stdout=subprocess.PIPE,text=True,stderr=subprocess.STDOUT)
    except subprocess.CalledProcessError:continue
    table=(out/"alt-reuse-trimmed.tm").read_bytes()
    size=(len(table.splitlines())-1)//2
    if size<=best:
        best=size;name="theorem"+"-".join(map(str,ix))
        (out/(name+".sites.json")).write_bytes(blob);(out/(name+".tm")).write_bytes(table)
        print(i,list(ix),size,name,flush=True)
    if size<=187:break
