from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;P=HERE.parent;sys.path.insert(0,str(P/'formula-encoding/pa196-backend'))
import baseline as e
reports=[]
for ix in range(5):
    src=P/f'physical-folds/plateau-layout2/beam-promising-{ix}.json';tree=e.s.tree(json.loads(src.read_text()));T=e.b.read_table((HERE/f'allocated-beam195-{ix}/candidate.native.tm').read_bytes().replace(b'#! start 74\n',b'#! start 0\n'));g,ps=e.b.decoder_map(T,tree);qby={p:q for q,pp in ps.items()for p in pp};left=[];right=[]
    def walk(n,p='',i=0):
        if e.s.leaf(n):return
        q=qby[p];item=(i,i+e.sp.size(n),p,q,n)
        if T[q,0]==(0,1,90):left.append(item)
        if T[q,0]==(0,1,12):right.append(item)
        walk(n[0],p+'0',i);walk(n[1],p+'1',i+e.sp.size(n[0]))
    walk(tree)
    pairs=[(a,b)for a in left for b in right if a[1]==b[0]]
    for j,(a,b)in enumerate(pairs):
        replacement=(a[4],b[4]);new=e.sp.apply_closed_splices(tree,{(a[0],b[1]):replacement});rows=e.s.sites(new)
        assert e.flat(new)==e.flat(tree)and e.s.graph_intervals(rows)==e.s.graph_arithmetic(rows)[0]==e.s.graph_intervals(e.s.sites(tree))
        unsafe=[i for i,(p,op,arg)in enumerate(rows)if (op,arg)==('CI',1)and p.endswith('000000')]
        p=HERE/f'pa1329-regroup-{ix}-{j}.json';raw=e.s.compact(rows);p.write_bytes(raw)
        report={'file':p.name,'source_index':ix,'interval':[a[0],b[1]],'children':[a[3],b[3]],'metrics':e.s.metrics(new),'CI1_unsafe_sites':unsafe,'sha256':hashlib.sha256(raw).hexdigest()};reports.append(report);print(json.dumps(report),flush=True)
(HERE/'pa1329-regroup-result.json').write_text(json.dumps(reports,indent=2)+'\n')
