from pathlib import Path
import sys,json,hashlib
BASE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(BASE/"q218-interface-20261127"))
historical="--rejected-source" in sys.argv
source_path=BASE/("q218-review-20261127/rejected-theorem-bank-before-validation.py" if historical else "q218-interface-20261127/theorem_bank.py")
if historical:
    import importlib.util
    spec=importlib.util.spec_from_file_location("rejected_bank_fixture_source",source_path)
    tb=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tb)
else:
    import theorem_bank as tb
from interface_checks import BY_NAME
d=tb.Objects()
f=d.ids[("F",)]
a=len(d.nodes)
assert d.intern(("I",a,f))==a
I=lambda x,y:d.intern(("I",x,y))
ident=I(a,a)
peirce=I(ident,a)
k1=I(a,peirce)
k2=I(a,ident)
mid=I(k2,ident)
s=I(k1,mid)
path=[("import",j) for j in range(len(d.nodes))]
for name,target,refs in [("K",k1,()),("K",k2,()),("S",s,()),("MP",mid,(2,0)),
                         ("MP",ident,(3,1)),("Peirce",peirce,()),("MP",a,(5,4)),("MP",f,(6,6))]:
    path.append(("derive",BY_NAME[name],(target,),refs))
try:
    ground,proof,bank=tb.replay_modules(d,[(None,path,7)])
    outcome={"rejected":False,"rows":len(proof),"last":proof[-1][1]}
except (ValueError,AssertionError,IndexError,KeyError) as e:
    outcome={"rejected":True,"reason":str(e)}
report={"source_sha256":hashlib.sha256(source_path.read_bytes()).hexdigest(),
        "fixture":"invalid dictionary with a=I(a,F); must reject before proof replay","dictionary_nodes":len(d.nodes),
        "outcome":outcome}
report["mode"]="rejected historical implementation" if historical else "corrected current implementation"
assert outcome["rejected"] != historical, report
if historical:
    assert report["source_sha256"]=="216506a1099be5c9e3052674c814a16b0f417452200743f8caa19188c590cf52"
    assert outcome["rows"]==8 and outcome["last"]==("Th",f)
receipt="bank-cycle-before.json" if historical else "bank-cycle-after.json"
(BASE/"q218-review-20261127"/receipt).write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print(json.dumps(report))
