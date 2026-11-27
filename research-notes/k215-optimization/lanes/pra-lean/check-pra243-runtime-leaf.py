"""Exact finite identities for the PRA243 engine and dense/native relabeling.
No execution samples are used to establish any unbounded statement.
"""
from pathlib import Path
from collections import deque
import hashlib, json, re, time

ROOT = Path(r"C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization")
OUT = ROOT / "lanes/pra-lean/pra243-runtime-leaf-check.json"
PINS = {
 "lanes/bb196-lean-build/pa196/M6/Source/PhysicalRegisters.lean": "8cf8cd9d3f3798d211936a9eed13877c8f3d7d63c8d866e3d6580fd87a5ba6cf",
 "lanes/bb196-lean-build/pa196/M6/Source/RootFrame.lean": "2b7e186366f6f0b780d0be868164a8dded9fb17719f3c94ef51fdd1a3b4c4368",
 "lanes/bb196-lean-build/pa196/M6/Source/FileInvariant.lean": "1e755d1062c54633a1e10b6fef4c37a8b0fdcb27e079db58267eccbacca3ce21",
 "lanes/bb196-lean-build/pa196/PA196/Frame.lean": "5d3d51f71f61dd3c9c2f8d4feb0a1b7687acf6cba5f35f194b0e43f6c489d4bc",
 "lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean": "4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2",
 "lanes/emitter-sharing/pra-next/pra243-S-L/machine.native.tm": "eafd9711fb2b8d4e281e10e3d738f56d303d970200c61e6618028baf759cb14d",
 "lanes/emitter-sharing/pra-next/pra243-S-L/machine.tm": "1a6dfa35fc90332e7044f9f524ec2711928eb9f65aae6d4f06b2bf3d5f2d532d",
 "lanes/emitter-sharing/pra-next/pra243-S-L/source.sites.json": "6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c",
 "lanes/emitter-sharing/pra-next/pra243-S-L/startup.json": "f9d8981b56c9e858e24935e6527b405a9999bf8b2c1804b2d38efb65b578e131",
 "lanes/bb196-lean-build/pa196/M6/Reference230.lean": "7cf01134aa19743505e125788fb01c6119a00c92e7d1bc4b30ffce35815d12be",
 "lanes/bb196-lean-build/pa196/M6/Native.lean": "2fbb5571c45dabec1f4d2218cc0ab0f90491ac14ec01f1804a8df34a35450f8c",
 "lanes/bb196-lean-build/pa196/M6/Runtime.lean": "bc4e5ca5e89c0144a9da084ddc2eab2ddc6485319014f58804a528ad7545a70f",
 "lanes/bb196-lean-build/pa196/M6/Zip.lean": "45117844aa6d25ab92b05276a80d2931ea28a75c9ab98f0bd9e5b12b1683050a",
 "lanes/bb196-lean-build/pa196/M6/Source/Semantics.lean": "8a3b455bd44831ce4f593dd32345dd53b17b8471bac13631b259e637faa88ce2",
 "lanes/k214-lean/literal-runtime-source-comparison.txt": "b10a719b092639a0ba931acacdaa47260b014924244831cd70b737d20a750a63",
}
def read(suffix):
    key = next(k for k in PINS if k.endswith(suffix))
    raw = (ROOT/key).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PINS[key], key
    return raw.decode("utf-8")

def tm(text):
    rows = {}
    for line in text.splitlines():
        if not line or line.startswith("#"): continue
        m = re.fullmatch(r"(\d+) ([01]) ([01]) ([LR]) (\d+)", line)
        assert m, line
        q,b,w,d,t = m.groups()
        key = (int(q),int(b))
        assert key not in rows, key
        rows[key] = (int(w),int(d=="R"),int(t))
    return rows

def reference(text):
    middle=text.split("def table230 : List (Row × Row) := [",1)[1].split("]",1)[0]
    rows={}
    pat=r"\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\),?"
    for q,line in enumerate(middle.strip().splitlines()):
        m=re.fullmatch(pat,line.strip())
        assert m,line
        a=m.groups()
        for b in range(2):
            w,d,t=a[3*b:3*b+3]
            rows[q,b]=(int(w=="true"),int(d=="true"),int(t))
    assert len(rows)==460
    return rows

def frozen(text):
    middle=text.split("def machine : M6.Zip.TMN",1)[1]
    rows={}
    pat=r"  \| (\d+), b => if b then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)"
    lines=middle.splitlines()[1:]
    for line in lines[:243]:
        m=re.fullmatch(pat,line)
        assert m,line
        q=int(m[1])
        assert q not in {k[0] for k in rows}
        for bit,k in [(1,2),(0,5)]:
            w,d,t=m[k],m[k+1],m[k+2]
            rows[q,bit]=(int(w=="true"),int(d=="true"),int(t))
    assert lines[243]=="  | _, _ => none"
    assert set(q for q,b in rows)==set(range(243))
    return rows

def engine_check(nat, ref, states):
    expected=[(q,b) for q in states for b in range(2) if not(b==0 and q in (113,198))]
    assert len(expected)==44 and len(set(expected))==44
    for row in expected: assert nat[row]==ref[row], ("engine",row)
    assert nat[198,0]==(1,0,40), "append-one tail"
    return expected

def relabel(dense,native):
    label={0:74}; pending=deque([0])
    while pending:
        q=pending.popleft()
        for b in range(2):
            a=dense.get((q,b)); c=native.get((label[q],b))
            assert (a is None)==(c is None),("terminal",q,b)
            if a is None: continue
            assert a[:2]==c[:2],("action",q,b,a,c)
            u,v=a[2],c[2]
            if u in label: assert label[u]==v,("target",q,b,u,v,label[u])
            else: label[u]=v; pending.append(u)
    assert set(label)==set(range(244))
    assert len(set(label.values()))==244
    assert label[243]==254
    assert set(q for q,b in native)==set(label.values())-{254}
    assert len(native)==len(dense)==486
    assert all(0<=t<244 for w,d,t in dense.values())
    for q in range(244):
        for b in range(2):
            a=dense.get((q,b)); c=native.get((label[q],b))
            assert c==(None if a is None else (a[0],a[1],label[a[2]]))
    return label

def main():
    started=time.monotonic()
    # Force all listed pins, including semantic sources not parsed below.
    for k in PINS: assert hashlib.sha256((ROOT/k).read_bytes()).hexdigest()==PINS[k],k
    native=tm(read("/machine.native.tm"))
    dense=tm(read("/machine.tm"))
    f=frozen(read("/Meaning.lean"))
    assert dense==f
    ref=reference(read("/Reference230.lean"))
    nsource=read("/Native.lean")
    x=nsource.split("def boxStates : List Nat :=",1)[1].split("]",1)[0]
    states=list(map(int,re.findall(r"\d+",x)))
    assert "if q = 113 ∨ q = 198 then []" in nsource
    engine_rows=engine_check(native,ref,states)
    label=relabel(dense,native)
    rejected=[]
    for name, mutant, check in [
        ("engine register-zero write",dict(native),lambda x:engine_check(x,ref,states)),
        ("wrong appended spare",dict(native),lambda x:engine_check(x,ref,states)),
        ("changed public transition",dict(dense),lambda x:relabel(x,native)),
    ]:
        if name=="engine register-zero write": mutant[0,0]=(0,1,94)
        elif name=="wrong appended spare": mutant[198,0]=(0,0,40)
        else:
            w,d,t=mutant[0,0];mutant[0,0]=(1-w,d,t)
        try: check(mutant)
        except AssertionError: rejected.append(name)
        else: raise AssertionError(("negative accepted",name))
    source=json.loads(read("/source.sites.json"))
    assert len(source)==3954
    assert all(isinstance(p,str) and set(p)<=set("01") for p,op,r in source)
    assert max(len(p) for p,op,r in source)==40
    assert source[50]==["101010010000","CD",1]
    assert all(isinstance(r,int) and 0<=r<9 for p,op,r in source if op in ("CI","CD"))
    startup=json.loads(read("/startup.json"))
    vs=startup["complete_frame"]["physical_file"]
    assert len(vs)>=10 and vs[:9]==[0,0,0,0,0,0,4,0,0]
    assert vs[9:]==[1]*(len(vs)-9)
    rho=[6,2,0,4,3,7,8,5,1]
    assert sorted(rho)==list(range(9))
    assert [vs[r] for r in rho]==startup["complete_frame"]["logical_registers"]
    result={
      "status":"EXACT_FINITE_IDENTITIES_PASS_NOT_LEAN_CHECK",
      "scope":"Exact engine hypotheses, all-row frozen/public/native identity and full-file startup shape. No sampled runtime inference.",
      "source_pins":PINS,
      "engine_rows_checked":[{"state":q,"read":b,"action":native[q,b]} for q,b in engine_rows],
      "append_one_tail":{"state":198,"read":0,"action":native[198,0]},
      "dense_to_native":[label[q] for q in range(244)],
      "dense_working_rows_checked":486,"halt_rows_checked":2,
      "frozen_dense_identity":True,"source_site_count":len(source),"max_source_path":40,"successor_closed_below":244,
      "all_state_labels_distinct":True,
      "startup_shape_only":{"full_file_length":len(vs),"spares":len(vs)-9,"logical_registers":[vs[r] for r in rho],"gap":startup["gap_marker"],"source_site":startup["source_ordinal"]},
      "negative_controls_rejected":rejected,
      "seconds":time.monotonic()-started,
    }
    OUT.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"status":result["status"],"engine_rows":len(engine_rows),"map_size":len(label),"full_file_length":len(vs),"spares":len(vs)-9,"negative_controls":len(rejected),"seconds":result["seconds"],"output_sha256":hashlib.sha256(OUT.read_bytes()).hexdigest()}))
if __name__=="__main__": main()
