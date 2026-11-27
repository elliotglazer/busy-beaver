from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;P=HERE.parent.parent;sys.path[:0]=[str(P/'formula-encoding/pa196-backend'),str(P/'integration')]
import baseline as e
import allocate_pa196 as a
source=HERE/'pa-round2-0-0-h5swap-direct-negation.json';parent=HERE/'folded20/candidate.native.tm';raw=parent.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'));tree=e.s.tree(json.loads(source.read_text()));groups,paths=e.b.decoder_map(T,tree);qby={p:q for q,ps in paths.items()for p in ps};N=dict(T)
assert 1339 not in groups
split=next(n for n in groups[1305] if e.sp.size(n)==202)
keep=next(n for n in groups[1305] if n!=split)
for role,dest in [(keep,1305),(split,1339)]:
    ps=[p for p in paths[1305] if e.s.subtree(tree,p)==role]
    for bit,ch in enumerate(role):
        assert not e.s.leaf(ch)
        targets={a.edge(T,1305,p,bit)[0] for p in ps}
        assert len(targets)==1 and None not in targets
        N[dest,bit]=(bit,1,next(iter(targets)))
    if dest==1339:
        for p in ps:
            parentq=qby[p[:-1]];bit=int(p[-1])
            assert all(e.s.subtree(tree,z)[bit]==role for z in paths[parentq])
            N[parentq,bit]=(bit,1,dest)
assert len(groups[1355])==1
for bit,ch in enumerate(next(iter(groups[1355]))):
    assert not e.s.leaf(ch)
    targets={a.edge(T,1355,p,bit)[0] for p in paths[1355]}
    assert len(targets)==1 and None not in targets
    N[1355,bit]=(bit,1,next(iter(targets)))
reach={74};todo=[74]
for q in todo:
    for bit in (0,1):
        z=N[q,bit][2]
        if z!=254 and z not in reach:reach.add(z);todo.append(z)
removed=sorted({q for q,b in N}-reach);N={k:v for k,v in N.items() if k[0]in reach}
engine=json.loads((P/'physical-folds/pa196-normalized-runtime-rows.json').read_text());er=engine.get('rows',engine.get('protected_rows'));assert all(N[r['q'],r['read']]==(r['write'],r['direction'],r['target']) for r in er)
ng,np=e.b.decoder_map(N,tree);newq={p:q for q,ps in np.items()for p in ps}
for p,q in qby.items():
    node=e.s.subtree(tree,p);want=1339 if q==1305 and node==split else q;assert newq[p]==want
    for bit,ch in enumerate(node):
        if e.s.leaf(ch):assert N[want,bit]==T[q,bit]
out=HERE/'unfolded20';out.mkdir(exist_ok=False);data=e.b.table_bytes(N,start=74);(out/'candidate.native.tm').write_bytes(data);receipt={'states':len(reach),'source':str(source),'parent':str(parent),'table_sha256':hashlib.sha256(data).hexdigest(),'removed':removed,'prefixes':len(qby),'leaf_actions_unchanged':True,'protected_runtime_rows_unchanged':True,'patches':[{'q':q,'read':b,'old':T[q,b],'new':act}for(q,b),act in N.items()if act!=T[q,b]]};(out/'patch-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
