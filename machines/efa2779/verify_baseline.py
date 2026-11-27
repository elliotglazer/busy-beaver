from pathlib import Path
import json, hashlib
r=Path(__file__).resolve().parent
p=r/'baseline'/'machine.tm'
T={}
for line in p.read_text(encoding='utf-8').splitlines():
    if not line.strip() or line.startswith('#'): continue
    q,s,w,d,t=line.split(); q,s,w,t=map(int,(q,s,w,t))
    assert (q,s) not in T and d in ('L','R') and s in (0,1) and w in (0,1)
    T[q,s]=(w,1 if d=='R' else -1,t)
Q={q for q,s in T}; H=303
assert Q==set(range(303)) and set(T)=={(q,b) for q in Q for b in (0,1)}
assert all(t in Q|{H} for w,d,t in T.values())
seen={0}; todo=[0]
for q in todo:
    for b in (0,1):
        t=T[q,b][2]
        if t!=H and t not in seen: seen.add(t); todo.append(t)
color={q:0 for q in Q}; color[H]=1
while True:
    sig={q:tuple((w,d,color[t]) for w,d,t in (T[q,0],T[q,1])) for q in sorted(Q)}
    lab={v:i for i,v in enumerate(sorted(set(sig.values())))}
    new={q:lab[sig[q]] for q in Q}; new[H]=len(lab)
    oldpairs={(a,b) for a in Q for b in Q if color[a]==color[b]}
    newpairs={(a,b) for a in Q for b in Q if new[a]==new[b]}
    color=new
    if oldpairs==newpairs: break
classes={}
for q in sorted(Q): classes.setdefault(color[q],[]).append(q)
q=0; h=0; tape=set(); rows=set()
for i in range(128704):
    b=int(h in tape); rows.add((q,b)); w,d,q=T[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
    assert q!=H
startup=json.loads((r/'baseline'/'startup.json').read_text(encoding='utf-8'))
native={}
for line in (r/'baseline'/'machine.native.tm').read_text(encoding='utf-8').splitlines():
    if not line.strip() or line.startswith('#'):continue
    a,b,w,d,t=line.split(); native[int(a),int(b)]=(int(w),1 if d=='R' else -1,int(t))
nativeQ={q for q,b in native}; order=[74]+sorted(nativeQ-{74})
ren=dict(zip(order,range(len(order))));ren[254]=303
assert len(nativeQ)==303
assert {(ren[a],b):(w,d,ren[t]) for (a,b),(w,d,t) in native.items()}==T
assert q==ren[startup['native_root']] and h==startup['head']
report={'working_states':len(Q),'rows':len(T),'graph_reachable_working_states':len(seen),'dense_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'native_dense_exact_isomorphism':True,'startup_steps':128704,'startup_state_dense':q,'startup_head':h,'startup_tape_ones':sorted(tape),'startup_distinct_rows':len(rows),'bisimulation_classes':len(classes),'nontrivial_bisimulation_classes':[a for a in classes.values() if len(a)>1],'scope':'Literal table well-formedness, graph reachability, exact native/dense renaming, finite blank prefix, maximal state-only strong bisimulation. Not a consistency calibration proof.'}
(r/'baseline-reproduction.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report,indent=2))
