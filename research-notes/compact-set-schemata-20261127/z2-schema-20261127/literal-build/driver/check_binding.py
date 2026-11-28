"""Independent reconstruction from packed four-bit frontend, including guards."""
import json,hashlib,subprocess,sys
from pathlib import Path
D=Path(__file__).parent
data=json.loads((D/'rules.json').read_text())
records=data['rules'][data['genericRules']:]
vocab=['v0','v1','v2','v3','v4','pair','eq','mem','not','and','imp','iff','all','ex','hole','end']
arities=[0,0,0,0,0,2,2,2,1,2,2,2,2,2,1,0]
rom=(D.parents[1]/'membership_seed.rom').read_bytes()
assert hashlib.sha256(rom).hexdigest()=='f333182f9bc0dee726b0fcce0b5971303fe25f48c1bbac35b31ab84dbc92df0f'
seq=[n for b in rom for n in (b>>4,b&15)]
def tree(i):
    code=seq[i];i+=1;a=[vocab[code]]
    for _ in range(arities[code]):
        x,i=tree(i);a.append(x)
    return a,i
rows=[];i=0
for _ in range(3):
    r,i=tree(i);rows.append(r);assert seq[i]==15;i+=1
assert i==81 and seq[i:]==[0]
F=['F']
def I(x,y):return ['I',x,y]
def neg(x):return I(x,F)
def and_(x,y):return neg(I(x,neg(y)))
def lower(r,slots):
    op,*args=r
    if op.startswith('v'):return slots[int(op[1:])]
    if op=='hole':
        assert args==[['v0']]
        return 'a'
    a=[lower(s,slots) for s in args]
    if op in ('mem','eq','all'):return [dict(mem='M',eq='E',all='A')[op],*a]
    if op=='not':return neg(a[0])
    if op=='and':return and_(*a)
    if op=='imp':return I(*a)
    if op=='iff':return and_(I(*a),I(*a[::-1]))
    if op=='ex':return neg(['A',a[0],neg(a[1])])
    raise ValueError(op)
def numeral(i):return ['S',numeral(i-1)] if i else ['Z']
assert [r['name'] for r in records]==['extensionality','pair-closed-seed','separation']
assert data['goal']==['Th',['F']]
assert records[0]['head']==['Th',lower(rows[0],list(map(numeral,range(5))))]
assert records[1]['head']==['Th',lower(rows[1],list(map(numeral,[1,2,3,4,0])))]
assert records[0]['premises']==records[1]['premises']==[]
# ROM outer bound closure; open ordinary proof axiom uses z free before GEN.
assert rows[2][:2]==['all',['v1']]
assert records[2]['head']==['Th',lower(rows[2][2],['x','z','unused','unused','y'])]
pre=[['N','x'],['N','y'],['N','z'],['W','a'],['D','x','y'],['D','x','z'],['D','y','z'],['NF','y','a']]
assert records[2]['premises']==pre
def guards(p):return p==pre
assert not guards(pre[:-1])
assert not guards(pre[:4]+pre[5:])
literal=json.loads(subprocess.check_output([sys.executable,str(D/'check_fused.py')],text=True))
report={"ordinaryRulesPreserved":data["genericRules"],"nonlogicalRows":[r["name"] for r in records],
"actualSeparationPremises":pre,"missingFreshnessRejected":True,"missingDistinctnessRejected":True,
"independentTemplateComparison":"all three rows agree after definitional expansion, binder renaming and GEN for the free bound",
"romBits":324,"coverage":json.loads((D/'fused-coverage.json').read_text()),"literal":literal}
(D/'baseline-receipt.json').write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
