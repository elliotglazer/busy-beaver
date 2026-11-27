"""Closed native partial lemmas, with no SYM or assumed UI in their closure.

Reference modules are read-only; only function definitions are loaded from
the proof builder. The replay bootstrap stops before its mutation/test main.
"""
from pathlib import Path
from functools import lru_cache
import ast, copy, hashlib, json

OUT=Path(__file__).resolve().parent
REF=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/logical-basis/bb195-metatheory')
parent=REF/'native-r-only-library-q218.json'
base=json.loads(parent.read_text())
assert hashlib.sha256(parent.read_bytes()).hexdigest()=='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=REF/'native-atom-alpha.py'
mod=ast.parse(builder.read_text())
exec(compile(ast.Module(body=[n for n in mod.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
a,b,z,u,v=[T('VAR','RevCadjPartial',s) for s in ('a','b','z','u','v')]

def conj(p,q):
    A=nodes[p][2];B=nodes[q][2];h=hyp(I(A,N(B)))
    return abstract(h,mp(mp(h,p),q))

# The reversed point aligns with the primitive outgoing E witness.
e=E(b,u);r=R(z,u);q=I(R(a,u),e)
M=AND(I(q,r),I(r,q));H=Q(u,M);C=AND(e,r)
hm=hyp(M);he=hyp(e)
rr=mp(neg_imp_left(hm),mp(call('k',e,R(a,u)),he))
point=abstract(hm,abstract(he,conj(he,rr)))
assert nodes[point][2]==I(M,I(e,C))
hH=hyp(H)
underq=mp(lift(u,point),hH)
# Q(e->C) implies (Ex e -> Ex C), using contraposition and normal K.
qcontra=forall_mp(u,underq,gen(u,contra_theorem(e,C)))
map_n=mp(call('distribution',N(C),N(e),u),qcontra)
exmap=contra(map_n)
hit=mp(exmap,ax('H5',u,b))
pointroot=export('reversedCadjRelatedMember',(a,b,z,u),abstract(hH,hit))
assert pointroot['output']==I(H,EX(u,C))

# A complement matrix can be negatively specialized using direct transport.
rz=R(z,u);ra=R(a,u)
CM=AND(I(rz,N(ra)),I(N(ra),rz));CH=Q(u,CM)
D=N(AND(R(z,v),R(a,v)))
cm=hyp(CM);ev=hyp(E(v,u));both=hyp(AND(R(z,v),R(a,v)))
rvz=neg_imp_left(both);rva=dne(neg_imp_right(both))
ruz=mp(mp(ax('H4',v,u,z),ev),rvz)
rua=mp(mp(ax('H4',v,u,a),ev),rva)
contr=mp(mp(neg_imp_left(cm),ruz),rua)
local=abstract(cm,abstract(ev,abstract(both,contr)))
assert nodes[local][2]==I(CM,I(E(v,u),D))
spec=mp(call('nativeSpecializationQuantifiedInputs',u,v,CM,D),gen(u,local))
# Explicit supplied quantified vacuity keeps this fragment independent of
# the gate's point orientation. Actual fresh guards can supply this formula.
disroot=export('complementNegativeSpecialization',(a,z,u,v),spec)
assert disroot['output']==I(Q(u,I(D,Q(u,D))),I(CH,D))

all_schemas={**schemas,pointroot['name']:pointroot,disroot['name']:disroot}
needed=set()
def visit(name):
    if name in needed:return
    needed.add(name)
    for row in all_schemas[name]['proof']:
        if row['rule']=='CALL':visit(row['args'][0])
for root in (pointroot,disroot):visit(root['name'])
templates=[s for s in base['templates'] if s['name'] in needed]+[pointroot,disroot]
primitives={r['rule'] for s in templates for r in s['proof'] if r['rule']!='CALL'}
assert not primitives & {'SYM','GATE','GATE_Q218','SUBST'}
cert={'format':'native-reversed-cadj-partial-v1','terms':terms,'templates':templates,
      'roots':[pointroot['name'],disroot['name']],
      'scope':'Conditional matrix lemmas; no native E-column equivalence or SYM.'}

reader=REF/'check-native-library-q218.py'
body=[]
for n in ast.parse(reader.read_text()).body:
    if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
    body.append(n)
env={'__file__':str(reader)}
exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay']
proved,sizes,depths,counts=replay(cert)
negative=[]
for mode in ('reverse_H5','reverse_H4','replace_existential_by_direct_member'):
    bad=copy.deepcopy(cert)
    if mode=='reverse_H5':
        next(r for s in bad['templates'] if s['name']==pointroot['name'] for r in s['proof'] if r['rule']=='H5')['args'].reverse()
    elif mode=='reverse_H4':
        args=next(r for s in bad['templates'] if s['name']==disroot['name'] for r in s['proof'] if r['rule']=='H4')['args']
        args[0],args[1]=args[1],args[0]
    else:
        next(s for s in bad['templates'] if s['name']==pointroot['name'])['output']=I(H,R(z,b))
    try:replay(bad)
    except (AssertionError,KeyError,IndexError):negative.append(mode)
    else:raise AssertionError(('invalid accepted',mode))
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
(OUT/'reversed-cadj-native-partial.json').write_bytes(raw)
receipt={'status':'CLOSED_NATIVE_PARTIAL_LEMMAS_REPLAY_PASS',
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),
 'primitive_closure':sorted(primitives),'templates':len(templates),
 'roots':{s['name']:{'compact_rows':len(s['proof']),'expanded_tree_nodes':sizes[s['name']],'depth':depths[s['name']]} for s in (pointroot,disroot)},
 'negative_controls':negative,
 'native_column_equivalence':False,'native_symmetry':False,'B_literal_iff':False,
 'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'replay_source_sha256':hashlib.sha256(reader.read_bytes()).hexdigest()}
(OUT/'reversed-cadj-native-partial-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
