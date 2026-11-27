from pathlib import Path
import sys,json,time
P=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes');sys.path[:0]=[str(P/'physical-folds'),str(P/'integration')];import pa_context as e;import allocate_bounded as a
O=P/'physical-folds/pa-v10-validation';selected=json.loads((O/'new-context-pairs.json').read_text())['selected'];result=[]
for rec in selected:
 T=e.b.read_table(Path(rec['table']).read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1));tree=e.s.tree(json.loads(Path(rec['source']).read_text()));groups,paths=e.b.decoder_map(T,tree)
 for removed,kept in[(rec['q'],rec['r']),(rec['r'],rec['q'])]:
  pi=lambda z:kept if z==removed else z
  N={(q,b):(w,d,pi(z))for(q,b),(w,d,z)in T.items()if q!=removed};cases=[(p,e.s.subtree(tree,p))for q in(removed,kept)for p in paths[q]];bit=rec['bit'];found=[];tested=0
  for target in sorted({q for q,b in N}):
   for w in(0,1):
    for direction in(-1,1):
     action=(w,direction,target);N[kept,bit]=action;tested+=1;ok=True
     for pre,n in cases:
      for b,ch in enumerate(n):
       if e.s.leaf(ch):continue
       z,_=a.edge(N,kept,pre,b)
       if z is None or ch not in groups.get(z,()):ok=False;break
      if not ok:break
     if ok:found.append(action)
  r={'name':rec['name'],'remove':removed,'keep':kept,'repair_read':bit,'source_occurrences':len(cases),'tested_actions':tested,'found':found};result.append(r);print(json.dumps(r),flush=True)
(O/'new-context-repair-results.json').write_text(json.dumps(result,indent=2)+'\n')
