from pathlib import Path
import sys, json, hashlib
HERE = Path(__file__).resolve().parent
P = HERE.parent
sys.path[:0] = [str(P/'formula-encoding/pa196-backend'), str(P/'integration')]
import baseline as e
src = P/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
tree = e.s.tree(json.loads(src.read_text()))
parent = HERE/'unfold1305-214/candidate.native.tm'
T = e.b.read_table(parent.read_bytes().replace(b'#! start 74\n', b'#! start 0\n'))
oldg, oldp = e.b.decoder_map(T, tree)
oldq = {p:q for q, ps in oldp.items() for p in ps}
engine = json.loads((P/'physical-folds/pa196-normalized-runtime-rows.json').read_text())
er = engine.get('rows', engine.get('protected_rows'))
for keep in [28,81]:
    N = dict(T)
    N[1331,1] = (1,1,90 if keep == 28 else 1330)
    N[1357,0] = T[1331,0]
    N[1357,1] = (1,1,1330 if keep == 28 else 90)
    if keep == 28:
        N[1333,0] = (0,1,1357)
    else:
        N[1312,1] = (1,1,1357)
    assert all(N[r['q'],r['read']] == (r['write'],r['direction'],r['target']) for r in er)
    g, ps = e.b.decoder_map(N,tree)
    now = {p:q for q, pp in ps.items() for p in pp}
    for p,q in oldq.items():
        n = e.s.subtree(tree,p)
        want = 1357 if q == 1331 and e.sp.size(n) != keep else q
        assert now[p] == want
        for b,ch in enumerate(n):
            if e.s.leaf(ch):
                assert N[want,b] == T[q,b]
    out = HERE/f'unfold1331-keep{keep}-214'
    out.mkdir(exist_ok=False)
    raw = e.b.table_bytes(N,start=74)
    (out/'candidate.native.tm').write_bytes(raw)
    report = {'scope':'State-neutral prefix/leaf-preserving candidate; no independent runtime replay yet','parent':str(parent),'states':len(N)//2,'keep_role_size':keep,'table_sha256':hashlib.sha256(raw).hexdigest(),'prefixes':len(oldq),'patches':[{'q':q,'read':b,'old':T[q,b],'new':act} for (q,b),act in N.items() if act != T[q,b]]}
    (out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
