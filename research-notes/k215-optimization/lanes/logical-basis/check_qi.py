"""Bounded schematic Hilbert proof: QI plus retained rows derives QS.
Independent certificate validation uses a separate axiom reconstruction below.
No proof assistant or full machine correctness claim.
"""
import importlib.util, json, hashlib
from pathlib import Path
BASE=Path(__file__).parent
s=importlib.util.spec_from_file_location('basis', BASE/'upstream_check_derivation.py')
u=importlib.util.module_from_spec(s); s.loader.exec_module(u)
old_ax=u.ax_formula
def ax_formula(name,a):
    if name=='QI':
        i,x=a; return u.I(u.Q(i,x),u.Q(i,u.Q(i,x)))
    assert name!='Q_stability', 'QS is not an axiom in this experiment'
    return old_ax(name,a)
u.ax_formula=ax_formula
i,a=map(u.P,('i','A')); qa=u.Q(i,a)
p=u.ax('QI',i,a)
qs=u.persistence_stable(qa,i,u.double(p))
assert u.form(qs)==u.I(u.NN(qa),qa)
# QI also supplies the usual universal elimination law using rho6 and seriality.
h=u.hyp(qa); z=u.hyp(u.Q(i,u.N(qa)))
qqa=u.mp(p,h)
qf=u.mp(u.mp(u.ax('rho2',i,qa,u.F),z),qqa)
f=u.mp(u.serial(i),qf)
exqa=u.ded(z,f)
t=u.ded(h,u.mp(u.ax('rho6',i,a),exqa))
assert u.form(t)==u.I(qa,a)
outputs={'quantified_stability':qs,'universal_elimination':t}
assert u.validate() and all(not u.nodes[n]['open'] for n in outputs.values())
# Independent reconstruction does not call the generator's ax_formula/validator.
def I(x,y): return ('I',x,y)
def Q(i,x): return ('Q',i,x)
F=('R',('zero',),('zero',))
def N(x): return I(x,F)
def Ex(i,x): return N(Q(i,N(x)))
def ax(n,args):
    if n=='K':
        x,y=args; return I(x,I(y,x))
    if n=='S':
        x,y,z=args; return I(I(x,I(y,z)),I(I(x,y),I(x,z)))
    if n=='rho1':
        i,b=args; return Ex(i,('E',i,b))
    if n=='rho2':
        i,x,y=args; return I(Q(i,I(x,y)),I(Q(i,x),Q(i,y)))
    if n=='rho6':
        i,x=args; return I(Ex(i,Q(i,x)),x)
    if n=='QI':
        i,x=args; return I(Q(i,x),Q(i,Q(i,x)))
    raise AssertionError('unpermitted axiom '+n)
def check(ns,outs,goals):
    for k,n in enumerate(ns):
        ps=n['parents']; r=n['rule']; f=n['formula']; op=set(n['open'])
        assert all(isinstance(p,int) and 0<=p<k for p in ps)
        if r=='hyp':
            assert not ps and op=={k} and n['args']==(k,)
        elif r=='mp':
            assert len(ps)==2
            major,minor=map(ns.__getitem__,ps)
            assert major['formula']==I(minor['formula'],f)
            assert op==set(major['open'])|set(minor['open'])
        elif r=='gen':
            assert len(ps)==1 and not op and not ns[ps[0]]['open']
            assert f==Q(n['args'][0],ns[ps[0]]['formula'])
        else:
            assert not ps and not op and f==ax(r,n['args'])
    for name,k in outs.items():
        assert not ns[k]['open'] and ns[k]['formula']==goals[name]
    return True
goals={'quantified_stability':I(N(N(qa)),qa), 'universal_elimination':I(qa,a)}
assert check(u.nodes,outputs,goals)
negative=dict(goals); negative['quantified_stability']=I(qa,N(qa))
try:
    check(u.nodes,outputs,negative)
except AssertionError:
    negative_rejected=True
else:
    raise AssertionError('altered conclusion accepted')
used=sorted(set(n['rule'] for n in u.nodes)-{'hyp','mp','gen'})
# Prune transient hypotheses/unconsumed construction nodes before storing certificate.
needed=set()
def visit(k):
    if k in needed:return
    for p in u.nodes[k]['parents']:visit(p)
    needed.add(k)
for k in outputs.values():visit(k)
order=sorted(needed); remap={k:j for j,k in enumerate(order)}
pruned=[]
for k in order:
    n=u.nodes[k]
    assert not n['open'], 'closed output must have no live-hypothesis ancestor'
    pruned.append({**n,'parents':tuple(remap[p] for p in n['parents']),'open':frozenset()})
po={k:remap[v] for k,v in outputs.items()}
assert check(pruned,po,goals)
cert={'nodes':[{**n,'open':[]} for n in pruned], 'outputs':po}
b=json.dumps(cert,separators=(',',':')).encode()+b'\n'
(BASE/'qi-certificate.json').write_bytes(b)
rec={'status':'SCHEMATIC_HILBERT_QI_TO_QS_CHECKED','nodes':len(pruned),'outputs':{k:{'node':po[k],'formula':goals[k]} for k in outputs},'axioms':used,'independent_rule_checker':True,'altered_final_rejected':negative_rejected,'closed_generalization_only':True,'freshness_conditions':None,'certificate_bytes':len(b),'certificate_sha256':hashlib.sha256(b).hexdigest(),'scope':'Finite parametric derivations, no Lean/Rocq or native machine theorem. Parameters are arbitrary numeric codes. QI is the only new axiom schema; QS is derived.'}
(BASE/'qi-result.json').write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:rec[k] for k in ('status','nodes','axioms','certificate_bytes','certificate_sha256','altered_final_rejected')}))
