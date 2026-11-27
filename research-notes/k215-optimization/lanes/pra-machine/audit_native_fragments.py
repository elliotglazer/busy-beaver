"""Bounded exact-CFG comparison of PRA fragments with PA-native fragments."""
from pathlib import Path
from collections import defaultdict
from functools import cache
import json,sys
P=Path(__file__).parent
sys.path[:0]=[str(P.parent/'formula-encoding/pa196-backend'),str(P.parent/'q-machine')]
import baseline as pa,c0_driver as d,pra_emitter as pe
s=pa.s
old=s.tree(json.loads((P/'pra-pa-native-vars.sites.json').read_text()))
@cache
def length(t):return 1 if s.leaf(t)else length(t[0])+length(t[1])
@cache
def key(t):
    G=s.graph_intervals(s.sites(t));incoming=defaultdict(set)
    for i,(eff,js)in enumerate(G):
        for j in js:incoming[j].add(i)
    F=[(tuple(e),tuple(js))for e,js in G];i=0
    while i<len(F):
        if F[i][0][0]!='increment':i+=1;continue
        j=i
        while j+1<len(F)and F[j][1]==(j+1,)and incoming[j+1]=={j}and F[j+1][0][0]=='increment':j+=1
        effects=sorted(F[k][0]for k in range(i,j+1))
        for k,effect in zip(range(i,j+1),effects):F[k]=(effect,F[k][1])
        i=j+1
    return tuple(F)
oldnodes={}
def visit(t,p=''):
    if s.leaf(t):return
    oldnodes.setdefault(t,p);visit(t[0],p+'0');visit(t[1],p+'1')
visit(old)
newnodes={t:name for name,t in pa.N.items()if 2<=length(t)<=150}
native=defaultdict(list)
for t,name in newnodes.items():native[key(t)].append((t,name))
rows=[];options=[]
for t,path in oldnodes.items():
    if not 2<=length(t)<=150:continue
    for v,name in native[key(t)]:
        if v==t:continue
        row={'source_path':path,'leaves':length(t),'pa_name':name,'old_boundary':s.boundary(t),'new_boundary':s.boundary(v),'old_metrics':s.metrics(t),'new_metrics':s.metrics(v),'exact_cfg':s.graph_intervals(s.sites(t))==s.graph_intervals(s.sites(v))}
        rows.append(row);options.append((t,v,row))
print(json.dumps({'candidate_count':len(rows),'candidates':rows,'pair2_equals_c0':pe.pair2==d.mac['I'],'pair2_cfg_equals_c0':key(pe.pair2)==key(d.mac['I'])},indent=2))
(P/'native-fragment-audit.json').write_text(json.dumps(rows,indent=2)+'\n')
