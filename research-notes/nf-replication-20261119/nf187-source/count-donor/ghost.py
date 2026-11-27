import alternate as a,json
out=a.out
rows=[x[:] for x in a.raw]
for idx,v in [(2871,4),(2893,5),(2993,4)]:rows[idx][1:]=["CB",v]
live=[*range(2871),2871,2893,2993,*range(3138,len(rows))]
cmd=a.f.commands(rows)
for pc in live:
    c=cmd[pc]
    edges=c[2:4] if c[0]=="CD" else (c[-1],)
    assert all(i in live for i in edges),(pc,c)
assert [cmd[i] for i in (2871,2893,2993)]==[("J",2893),("J",2993),("J",3138)]
(out/"ghost.sites.json").write_bytes((json.dumps(rows,separators=(",",":"))+"\n").encode())
(out/"ghost.live.json").write_bytes((json.dumps([rows[i] for i in live],separators=(",",":"))+"\n").encode())
print("reachable-superset",len(live))
