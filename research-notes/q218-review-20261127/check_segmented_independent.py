"""Independent small explicit-run and malformed-circuit probes."""
from pathlib import Path
import hashlib,importlib.util,json
BASE=Path(__file__).resolve().parent.parent
SRC=BASE/"q218-interface-20261127/segmented_circuit_history.py"
spec=importlib.util.spec_from_file_location("segmented_peer",SRC)
m=importlib.util.module_from_spec(spec)
import sys
sys.modules[spec.name]=m;spec.loader.exec_module(m)
def circuit(inputs,width,mapping):
    gates=[(0,),(1,)]
    z=inputs;o=inputs+1
    def nand(a,b):
        gates.append((2,a,b));return inputs+len(gates)-1
    def inv(a):return nand(a,a)
    def and_(a,b):return inv(nand(a,b))
    def or_(a,b):return nand(inv(a),inv(b))
    outputs=[z]*width
    for word,value in mapping.items():
        if value==0: continue
        terms=[i if (word>>(inputs-1-i))&1 else inv(i) for i in range(inputs)]
        t=o
        for a in terms:t=and_(t,a)
        for bit in range(width):
            if (value>>(width-1-bit))&1: outputs[bit]=or_(outputs[bit],t)
    return m.Circuit(inputs,tuple(gates),tuple(outputs))
def diagram(Q,W,blocks,S,lengths,rows):
    jb=m.width(blocks);ub=m.width(S)
    hs=m.width(2*W);ts=2*W+1;qs=m.width(Q-1)
    def rowcode(r):
        q,h,tape=r;return (q<<(hs+ts))|(h<<ts)|tape
    lc=circuit(jb,ub,lengths)
    rc=circuit(jb+ub,qs+hs+ts,{(j<<ub)|u:rowcode(r) for (j,u),r in rows.items()})
    return m.Diagram(blocks,S,W,lc,rc)
counts={"accepted":0,"rejected":0,"budget":0}
def good(tab,d,steps):
    assert m.check(tab,d.code())==steps
    assert m.Diagram.parse(d.code(),len(tab)+1).code()==d.code()
    counts["accepted"]+=1
def bad(tab,value):
    try:m.check(tab,value)
    except m.Invalid:counts["rejected"]+=1
    else:raise AssertionError("malformed diagram accepted")
one=[[(1,1,1),(1,1,1)]]
d=diagram(2,1,1,1,{0:1},{(0,0):(0,1,0),(0,1):(1,2,2)})
good(one,d,1)
two=[[(0,1,1),(0,1,1)],[(1,-1,2),(1,-1,2)]]
rows={(0,0):(0,1,0),(0,1):(1,2,0),(1,0):(1,2,0),(1,1):(2,1,1)}
d2=diagram(3,1,2,1,{0:1,1:1},rows);good(two,d2,2)
single=diagram(3,1,1,2,{0:2},{(0,0):rows[0,0],(0,1):rows[0,1],(0,2):rows[1,1]})
good(two,single,2)
# Two individually valid pieces with an unpaid head-position reset at their join.
changed=dict(rows);changed[1,0]=(1,1,0);changed[1,1]=(2,0,2)
bad(two,diagram(3,1,2,1,{0:1,1:1},changed).code())
for rr in (
 {(0,0):(0,1,1),(0,1):(1,2,3)}, # nonblank
 {(0,0):(0,1,0),(0,1):(1,2,3)}, # untouched cell changed
 {(0,0):(0,1,0),(0,1):(0,1,0)}, # stutter
 {(0,0):(0,1,0),(0,1):(1,3,2)}, # head out of range
):
    bad(one,diagram(2,1,1,1,{0:1},rr).code())
bad(one,diagram(2,0,1,1,{0:1},{(0,0):(0,0,0),(0,1):(1,0,1)}).code())
bad(one,diagram(2,1,1,1,{0:0},{(0,0):(0,1,0)}).code())
bad(one,d.code()*2) # trailing payload
bad(one,0)
# An invalid forward/cyclic NAND edge is rejected at parsing.
cycle=m.Circuit(1,((2,1,0),),(1,))
bad(one,m.Diagram(1,1,1,cycle,d.row).code())
# Caller limits are reported as limits, never accepted/rejected histories.
try:m.check(two,d2.code(),max_steps=1)
except m.WorkBudget:counts["budget"]+=1
else:raise AssertionError("work budget lost")
print(json.dumps({"status":"PASS","counts":counts,"source_sha256":hashlib.sha256(SRC.read_bytes()).hexdigest(),"scope":"Generic literal-step semantics and malformed examples; not the Q enumerator compiler"},indent=2))
