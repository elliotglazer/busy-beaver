"""Contract each leftmost scalar subtree at a chosen depth; keep dead siblings as decoder donors."""
import sys,json,bisect
import alternate as a
out=a.out
ms=tuple(map(int,sys.argv[1]))
rows=[];live=[];pc_orig=[]
for i,(p,k,x) in enumerate(a.raw):
    hits=[(prefix,lo,hi,m) for (prefix,lo,hi),m in zip(a.cuts,ms) if lo<=i<hi]
    if not hits:
        live.append(len(rows));pc_orig.append(i);rows.append([p,k,x]);continue
    base,lo,hi,m=hits[0]
    if m>len(a.raw[lo][0])-len(base):sys.exit(1)
    entry=base+"0"*m
    if i==lo:
        live.append(len(rows));pc_orig.append(i);rows.append([entry,"CB",m])
    elif not p.startswith(entry):
        pc_orig.append(i);rows.append([p,k,x])
cs=a.f.commands(rows)
live_set=set(live)
for j in live:
    c=cs[j];i=pc_orig[j]
    arcs=c[2:4] if c[0]=="CD" else (c[-1],)
    assert all(z in live_set for z in arcs)
    if i in (2871,2893,2993):
        assert tuple(pc_orig[z] for z in arcs)==({2871:2893,2893:2993,2993:3138}[i],)
    else:
        orig=a.g[i]
        old_arcs=orig[2:4] if orig[0]=="CD" else (orig[-1],)
        assert tuple(pc_orig[z] for z in arcs)==old_arcs
for name,data in [("sites",rows),("live",[rows[i] for i in live])]:
    (out/f"var.{name}.json").write_bytes((json.dumps(data,separators=(",",":"))+"\n").encode())
