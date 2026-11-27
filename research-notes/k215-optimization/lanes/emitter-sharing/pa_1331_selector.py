from pathlib import Path
import sys,json,hashlib,itertools
HERE=Path(__file__).resolve().parent;P=HERE.parent;sys.path[:0]=[str(P/'formula-encoding/pa196-backend'),str(P/'integration')]
import baseline as e
import allocate_pa196 as a
src=P/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json';tree=e.s.tree(json.loads(src.read_text()));parent=HERE/'unfold1305-214/candidate.native.tm';raw=parent.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'));g,paths=e.b.decoder_map(T,tree);qs=sorted({q for q,b in T});target={p:a.edge(T,1331,p,1)[0]for p in paths[1331]};results=[];tested=0
for w,d,q in itertools.product([0,1],[-1,1],qs):
 if q==1357:continue
 tested+=1;N=dict(T);N[1331,1]=(w,d,q)
 if any(a.edge(N,1331,p,1)[0]!=z for p,z in target.items()):continue
 gg,pp=e.b.decoder_map(N,tree);oldq={p:q for q,ps in paths.items()for p in ps};newq={p:q for q,ps in pp.items()for p in ps}
 if newq!=oldq:continue
 results.append({'action':[w,d,q]})
report={'parent_sha256':hashlib.sha256(raw).hexdigest(),'row':[1331,1],'tested':tested,'affected_prefixes':len(target),'passing_actions':results,'scope':'Exact known-prefix edge restoration only; no runtime acceptance from this scan.'};(HERE/'pa-1331-selector-result.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
