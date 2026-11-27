from pathlib import Path
import hashlib
root=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes')
s=(root/'emitter-sharing/locked1329_corrected.py').read_text()
s=s.replace('from collections import defaultdict','from collections import defaultdict, Counter')
s=s.replace('P=Path(__file__).parent;sys.path[:0]=',"P=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing'); OWN=Path(__file__).parent;sys.dont_write_bytecode=True;sys.path[:0]=")
s=s.replace('if leaf(q) or q in locked:return []','if leaf(q):return []')
s=s.replace('def expand(q,p=\'\'):', '''def occurrences(q,p=''):
 if leaf(q):return
 yield p,q
 for bit,ch in enumerate(N[q]):yield from occurrences(ch,p+str(bit))
def replace_at(q,path,new):
 if not path:return new
 bit=int(path[0]);children=list(N[q]);children[bit]=replace_at(children[bit],path[1:],new)
 return node(tuple(children))
def expand(q,p=''):''')
s=s.replace('deadline=start+30','deadline=start+35')
s=s.replace('range(1,31)','range(1,13)')
s=s.replace('''    for q in sorted(reachable(parent)):
     for dr,new in rotations(q):''','''    occ=list(occurrences(parent));counts=Counter(q for _,q in occ)
    for path,q in occ:
     if depth==1 and counts[q]<2:continue
     for dr,new in rotations(q):''')
s=s.replace('rr=replace(parent,q,new);evaluated+=1','rr=replace_at(parent,path,new);evaluated+=1')
s=s.replace("'scope':'all_occurrences'","'scope':'one_occurrence','source_path':path")
s=s.replace("out=P/'locked1329-corrected'","out=OWN/'occurrence-local'")
s=s.replace("'Locked1329 subtree: no rotation inside its DAG and exact anchor required throughout. CI1 leaf paths cannot end in six zeros. Closed-factor rotations, exact primitive word and two CFG checks. Context score is heuristic; no table accepted.'","'One-occurrence closed-factor rotations, starting with a multiply used subtree. Exact1329 anchor remains somewhere but its individual occurrences may change. CI1 tail guard and exact primitive word/two CFG checks. Heuristic source score only; no table emitted.'")
out=root/'physical-folds/k214-next/occurrence_local.py';out.write_text(s)
print(hashlib.sha256(out.read_bytes()).hexdigest())
