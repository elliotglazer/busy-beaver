from pathlib import Path
import json,sys,subprocess,os
import cut
out=Path(__file__).resolve().parent
rows=cut.new
def tree(items):
    t={}
    for p,k,x in items:
        s=t
        for bit in p[:-1]:s=s.setdefault(bit,{})
        s[p[-1]]=(k,x)
    return t
def flat(t,p=""):
    if isinstance(t,tuple):yield [p,*t];return
    for b in "01":yield from flat(t[b],p+b)
def paths(p):return [p[:i] for i in range(len(p))]
def at(t,p):
    for b in p:t=t[b]
    return t
best=189; valid=0;receipt=[]
for p in sorted(set(paths(rows[2871][0])+paths(rows[2870][0]))):
    if not p:continue
    for b in "01":
        t=tree(rows);g=at(t,p)
        if not isinstance(g[b],dict):continue
        if b=="0":a,bb,c=g["0"]["0"],g["0"]["1"],g["1"];rep={"0":a,"1":{"0":bb,"1":c}}
        else:a,bb,c=g["0"],g["1"]["0"],g["1"]["1"];rep={"0":{"0":a,"1":bb},"1":c}
        at(t,p[:-1])[p[-1]]=rep
        r=list(flat(t))
        if any(s[1]=="CD" and s[0][-1]!=u[0][-1] for s,u in zip(r,rows)):continue
        try:graph=cut.register_program(r)
        except IndexError:continue
        if graph!=cut.after:continue
        valid+=1;stem="try"
        (out/(stem+".sites.json")).write_text(json.dumps(r,separators=(",",":"))+"\n",newline="\n")
        def run(name,*args):
            pr=subprocess.run([sys.executable,"-B",str(out/(name+".py")),*args],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            return pr.stdout if pr.returncode==0 else ""
        cp=run("context_pack",stem)
        if not cp:continue
        n=int(cp.split()[-1]); final=n
        if n<=196:
            trim=run("donor_trim",stem,stem+"-reuse")
            if trim:final=int(trim.split()[-1])
        receipt.append([p,b,n,final])
        if final<best:
            best=final
            for f in (stem+".sites.json",stem+"-reuse-trimmed.tm"):
                (out/f.replace("try",f"rotation{best}")).write_bytes((out/f).read_bytes())
            print(p,b,n,best,flush=True)
        if best<=187:break
    if best<=187:break
(out/"rotation.json").write_text(json.dumps({"valid_rotations":valid,"priced":receipt,"best":best},indent=2))
