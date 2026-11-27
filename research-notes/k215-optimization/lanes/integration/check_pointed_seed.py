"""Classical FOL certificates for the conditional-pointed K seed.
The complete old closure remains in the premise. This does NOT prove a
translation between the weaker numeric no-G calculi.
"""
from pathlib import Path
import ast,json,hashlib
H=Path(__file__).resolve().parent
source=H.parent/'equality-seed/check_safe_seed_fol.py'
parsed=ast.parse(source.read_text())
# Import definitions only, so original certificates are never regenerated.
pre=[]
for node in parsed.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='outs' for t in node.targets):break
    pre.append(node)
exec(compile(ast.Module(body=pre,type_ignores=[]),str(source),'exec'))
checker=next(n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name=='check')
exec(compile(ast.Module(body=[checker],type_ignores=[]),str(source),'exec'))

@lru_cache(None)
def pointed(a,b):
    c=fresh()
    return Ex(c,And(clp(c),I(N(B(a,b)),M(b,c))))

@lru_cache(None)
def pointed_safe(a,b):
    c=fresh()
    return N(All(c,I(cls(c),N(I(N(B(a,b)),M(b,c))))))

def pointed_forward(a,b):
    hs=hyp(pointed_safe(a,b));ex=notall(hs);c=fresh()
    hc=hyp(sub(form(ex)[2],form(ex)[1],c))
    cs=negleft(hc);p=dne(negright(hc));cp=mp(cl_forward(c),cs)
    return ii(hs,ee(ex,c,hc,ei(pointed(a,b),c,ai(cp,p))))

def pointed_reverse(a,b):
    hp=hyp(pointed(a,b));ha=hyp(pointed_safe(a,b)[1]);c=fresh()
    hc=hyp(sub(form(hp)[2],form(hp)[1],c))
    cs=mp(cl_reverse(c),ae(hc,0));p=ae(hc,1)
    result=ee(hp,c,hc,mp(mp(ue(ha,c),cs),p))
    return ii(hp,ii(ha,result))

def pointed_to_seed(a):
    b=fresh();schema=All(b,pointed(a,b));hp=hyp(schema)
    goal=seed_p(a);ng=hyp(N(goal))
    # If any Q(a,b) holds, the pointed container supplies a witness for
    # every instance of the old initial request.
    y=fresh();hy=hyp(N(B(a,y)));py=ue(hp,y);c=fresh()
    hc=hyp(sub(form(py)[2],form(py)[1],c))
    cl=ae(hc,0);mem=mp(ae(hc,1),hy)
    req=reqp(a,c);t=req[1];ht=hyp(req[2][1])
    rw=ei(req[2][2],y,ai(hy,mem));rq=ui(t,ii(ht,rw))
    witness=ei(goal,c,ai(rq,cl));contr=ee(py,c,hc,mp(ng,witness))
    none=ui(y,ii(hy,contr))
    # With no Q(a,y), any pointed container has a vacuous old request.
    pa=ue(hp,a);d=fresh();hd=hyp(sub(form(pa)[2],form(pa)[1],d))
    req=reqp(a,d);z=req[1];hz=hyp(req[2][1])
    rw=efq(mp(ue(none,z),hz),req[2][2]);rq=ui(z,ii(hz,rw))
    witness=ei(goal,d,ai(rq,ae(hd,0)))
    result=dne(ii(ng,ee(pa,d,hd,mp(ng,witness))))
    return ii(hp,result)

out={'pointed_safe_to_positive':pointed_forward('A','B'),
     'pointed_positive_to_safe':pointed_reverse('A','B'),
     'all_pointed_implies_original_seed':pointed_to_seed('A')}
goals={k:form(v) for k,v in out.items()}
check(ns,out,goals)
def tuplify(v):
    if isinstance(v,list):return tuple(tuplify(x) for x in v)
    if isinstance(v,dict):return {k:tuplify(x) for k,x in v.items()}
    return v
cert={'nodes':[{**n,'opened':sorted(n['opened'])} for n in ns],'outputs':out,'goals':goals,
      'scope':'Classical first-order proof with arbitrary B,M,S, no equality, choice or set axioms. Not a numeric no-G calculus translation.'}
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
assert len(raw)<250000
stored=tuplify(json.loads(raw));check(stored['nodes'],stored['outputs'],stored['goals'])
wrong=dict(stored['goals']);wrong['all_pointed_implies_original_seed']=N(goals['all_pointed_implies_original_seed'])
try:check(stored['nodes'],stored['outputs'],wrong)
except AssertionError:pass
else:raise AssertionError('wrong conclusion accepted')
(H/'pointed-seed-certificate.json').write_bytes(raw)
result={'status':'PASS','nodes':len(ns),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(out),'negative_control':'wrong conclusion rejected','scope':cert['scope']}
(H/'pointed-seed-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
