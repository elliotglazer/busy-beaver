"""Use PA-native variable pushes; certify only independent increments commute."""
from pathlib import Path
import json,sys,hashlib
P=Path(__file__).parent
sys.path[:0]=[str(P.parent/'formula-encoding/pa196-backend'),str(P.parent/'q-machine')]
import baseline as pa,c0_driver as d
s=pa.s
old=s.tree(json.loads((P/'q-merged-pa-source.sites.json').read_text()))
replace={d.mac[k]:pa.mac[v]for k,v in [('a','b'),('b','a'),('c','c')]}
seen=[]
def go(t,p=''):
    if t in replace:
        seen.append(p);return replace[t]
    return t if s.leaf(t)else(go(t[0],p+'0'),go(t[1],p+'1'))
new=go(old);a=s.sites(old);b=s.sites(new);A=s.graph_intervals(a);B=s.graph_intervals(b)
assert len(a)==len(b)
assert B==s.graph_arithmetic(b)[0]
incoming={i:[]for i in range(len(a))}
for i,(e,js)in enumerate(A):
    for j in js:incoming[j].append(i)
diff=[i for i in range(len(a))if A[i]!=B[i]]
pairs=[]
while diff:
    i=diff.pop(0);j=diff.pop(0);assert j==i+1
    e1,t1=A[i];e2,t2=A[j]
    assert e1[0]==e2[0]=='increment' and e1[1]!=e2[1]
    assert A[i][1]==B[i][1]==[j] and A[j][1]==B[j][1]
    assert B[i][0]==e2 and B[j][0]==e1
    assert incoming[j]==[i]
    pairs.append({'first':i,'second':j,'registers':[e1[1],e2[1]],'second_has_only_first_predecessor':True})
assert len(pairs)==len(seen)
raw=s.compact(b);(P/'q-merged-native-vars.sites.json').write_bytes(raw)
report={'status':'EXACT_CFG_WITH_INDEPENDENT_INCREMENT_COMMUTATIONS','old_sha256':hashlib.sha256(s.compact(a)).hexdigest(),'new_sha256':hashlib.sha256(raw).hexdigest(),'old_metrics':s.metrics(old),'new_metrics':s.metrics(new),'replacement_count':len(seen),'commuting_pairs':pairs,'proof':'Each replaced pair is two unconditional increments of distinct registers with no entry into the second instruction. Natural addition commutes; after both steps the state and successor agree. All remaining CFG effects and successors are identical.'}
(P/'q-merged-native-vars.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='commuting_pairs'},indent=2))
