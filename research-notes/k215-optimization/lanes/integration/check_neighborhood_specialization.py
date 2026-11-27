"""Linked finite schematic proofs of neighborhood specialization and probe alpha.
No primitive E symmetry, no G, no assumed quantifier specialization.
"""
from pathlib import Path
import json,hashlib,ast,gzip
from functools import lru_cache
H=Path(__file__).resolve().parent
# Load definitions only, avoiding the other generator's top-level proof run.
transport_source=(H/'check_neighborhood_transport.py').read_text()
exec(compile(transport_source.split("\na,b,v=map(u.P,")[0],str(H/'check_neighborhood_transport.py'),'exec'))
modal_tree=ast.parse((L/'equality-seed/check_modal.py').read_text())
for node in modal_tree.body:
    if isinstance(node,ast.FunctionDef)and node.name in ('contrapose','negvac','impvac','allvac'):
        exec(compile(ast.Module(body=[node],type_ignores=[]),'modal-helper','exec'))
base_cert=json.loads((L/'equality-seed/combined-certificate.json').read_text())
assert hashlib.sha256((L/'equality-seed/combined-certificate.json').read_bytes()).hexdigest()=='3dc6199b3b476ce91ea8b584027de540a90b85efc606fb56d4bb21a39d8df161'
@lru_cache(None)
def reverse(kind,x,y,z):
    if x==y:
        f=R(x,z)if kind=='first'else R(z,x)
        return u.mp(u.ax('K',I(f,f),E(x,y)),u.ident(f))
    name='reverse_'+kind+('_d_equals_b'if z==y else '_generic')
    ts=[]
    for row in base_cert['terms']:
        if row[0]=='parameter':ts.append({'a':x,'b':y,'d':z}[row[1]])
        elif row[0]=='zero':ts.append(('zero',))
        else:ts.append((row[0],*[ts[i]for i in row[1:]]))
    root=base_cert['outputs'][name];need=set();todo=[root]
    while todo:
        i=todo.pop()
        if i not in need:need.add(i);todo.extend(base_cert['nodes'][i][2])
    ids={}
    for i in sorted(need):
        rule,f,ps,ar=base_cert['nodes'][i]
        ids[i]=u.put(rule,ts[f],tuple(ids[k]for k in ps),tuple(ts[k]for k in ar))
    return ids[root]
def direct(kind,x,y,z):return u.ax('rho5',y,z,x)if kind=='first'else u.ax('rho3',x,y,z)
def left(x,y):
    h=u.hyp(And(x,y));nx=u.hyp(N(x));hx=u.hyp(x)
    arrow=u.ded(hx,u.mp(u.efq(N(y)),u.mp(nx,hx)))
    return u.ded(h,u.mp(u.ax('DNE',x),u.ded(nx,u.mp(h,arrow))))
def right(x,y):
    h=u.hyp(And(x,y));ny=u.hyp(N(y));arrow=u.mp(u.ax('K',N(y),x),ny)
    return u.ded(h,u.mp(u.ax('DNE',y),u.ded(ny,u.mp(h,arrow))))
def rel_vac(x,y,i):
    delta=I(E(x,y),Q(i,E(x,y)));r=I(R(x,y),Q(i,R(x,y)))
    core=Q(i,I(sc(x,y,i,i),N(sr(y,i,i))))
    nr=u.hyp(N(r));hr=u.hyp(r)
    tail=u.ded(hr,u.mp(u.efq(core),u.mp(nr,hr)))
    arrow=u.mp(u.ax('K',I(r,core),delta),tail)
    return u.mp(u.ax('DNE',r),u.ded(nr,u.mp(u.ax('SafeSeed',x,y,i),arrow)))
@lru_cache(None)
def vac(i,f):
    if f==u.F:return u.efq(Q(i,f))
    if f[0]=='R':return rel_vac(f[1],f[2],i)
    if f[0]=='E':return eq_vac(f[1],f[2],i)
    if f[0]=='I':return impvac(i,f[1],f[2],vac(i,f[1]),vac(i,f[2]))
    if f[0]=='Q':return allvac(i,f[1],f[2],vac(i,f[2]))
    raise AssertionError(('unsupported vacuity',f))
def exists_dist(i,a,b):
    hab=u.hyp(I(a,b));nb=u.hyp(N(b));ha=u.hyp(a)
    cp=u.ded(hab,u.ded(nb,u.ded(ha,u.mp(nb,u.mp(hab,ha)))))
    hq=u.hyp(Q(i,I(a,b)));hea=u.hyp(Ex(i,a));hqnb=u.hyp(Q(i,N(b)))
    qnba=u.mp(u.normal(i,cp),hq)
    qna=u.mp(u.mp(u.ax('rho2',i,N(b),N(a)),qnba),hqnb)
    return u.ded(hq,u.ded(hea,u.ded(hqnb,u.mp(hea,qna))))
def exists_vacuous(i,f):
    nf=u.hyp(N(f));ef=u.hyp(Ex(i,f))
    qnf=u.mp(negvac(i,f,vac(i,f)),nf)
    return u.ded(ef,u.mp(u.ax('DNE',f),u.ded(nf,u.mp(ef,qnf))))
def atom(kind,i,a):return R(i,a)if kind=='first'else R(a,i)
def bi(kind,i,a,b):return Iff(atom(kind,i,a),atom(kind,i,b))
@lru_cache(None)
def spec(kind,v,d,a,b):
    source=bi(kind,v,a,b);target=bi(kind,d,a,b)
    if a==b:
        refl=and_intro(u.ident(atom(kind,d,a)),u.ident(atom(kind,d,a)))
        return u.mp(u.ax('K',target,Q(v,source)),refl)
    he=u.hyp(E(v,d));hs=u.hyp(source)
    av,bv,ad,bd=atom(kind,v,a),atom(kind,v,b),atom(kind,d,a),atom(kind,d,b)
    fwd=u.mp(left(I(av,bv),I(bv,av)),hs);back=u.mp(right(I(av,bv),I(bv,av)),hs)
    xa=u.hyp(ad);avp=u.mp(u.mp(reverse(kind,v,d,a),he),xa)
    bdp=u.mp(u.mp(direct(kind,v,d,b),he),u.mp(fwd,avp))
    xb=u.hyp(bd);bvp=u.mp(u.mp(reverse(kind,v,d,b),he),xb)
    adp=u.mp(u.mp(direct(kind,v,d,a),he),u.mp(back,bvp))
    point=u.ded(hs,u.ded(he,and_intro(u.ded(xa,bdp),u.ded(xb,adp))))
    assert u.form(point)==I(source,I(E(v,d),target))
    hq=u.hyp(Q(v,source));univ=u.mp(u.normal(v,point),hq)
    extarget=u.mp(u.mp(exists_dist(v,E(v,d),target),univ),u.ax('rho1',v,d))
    return u.ded(hq,u.mp(exists_vacuous(v,target),extarget))
def alpha(kind,v,w,a,b):
    old=Q(v,bi(kind,v,a,b));new=Q(w,bi(kind,w,a,b))
    if v==w:return u.ident(old)
    h=u.hyp(old);return u.ded(h,u.mp(u.normal(w,spec(kind,v,w,a,b)),u.mp(vac(w,old),h)))
a,b,v,d,w=map(u.P,('a','b','v','d','w'))
outputs={};goals={};conditions={}
def save(name,p,goal,ass):
    assert u.form(p)==goal and not u.nodes[p]['open'];outputs[name]=p;goals[name]=goal;conditions[name]=set(ass)
for kind,label in [('first','Bin'),('second','Bout')]:
    for suffix,dest,aa,bb,ass in [
        ('generic',d,a,b,[(a,b),(v,d),(v,a),(v,b),(d,a),(d,b)]),
        ('d_eq_a',a,a,b,[(a,b),(v,a),(v,b)]),
        ('d_eq_b',b,a,b,[(a,b),(v,a),(v,b)]),
        ('a_eq_b',d,a,a,[])]:
        save(label+'_spec_'+suffix,spec(kind,v,dest,aa,bb),I(Q(v,bi(kind,v,aa,bb)),bi(kind,dest,aa,bb)),ass)
    save(label+'_alpha_same_probe',alpha(kind,v,v,a,b),I(Q(v,bi(kind,v,a,b)),Q(v,bi(kind,v,a,b))),[])
    ass=[(a,b),(v,w),(v,a),(v,b),(w,a),(w,b)]
    save(label+'_alpha_generic',alpha(kind,v,w,a,b),I(Q(v,bi(kind,v,a,b)),Q(w,bi(kind,w,a,b))),ass)
    # The a=b specialization is a propositional identity, so no assumption a!=b is hidden.
    save(label+'_alpha_a_eq_b',alpha(kind,v,w,a,a),I(Q(v,bi(kind,v,a,a)),Q(w,bi(kind,w,a,a))),[(v,w),(v,a),(w,a)])
assert u.validate()
need=set();todo=list(outputs.values())
while todo:
    i=todo.pop()
    if i not in need:need.add(i);todo.extend(u.nodes[i]['parents'])
order=sorted(need);ids={i:j for j,i in enumerate(order)};terms=[];ti={}
def term(t):
    if t in ti:return ti[t]
    row=list(t)if t[0]in('zero','parameter')else[t[0],*[term(x)for x in t[1:]]]
    i=len(terms);terms.append(row);ti[t]=i;return i
ns=[]
for i in order:
    n=u.nodes[i];assert not n['open']
    ns.append([n['rule'],term(n['formula']),[ids[j]for j in n['parents']],[term(x)for x in n['args']]])
cert={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':ns,'outputs':{n:ids[i]for n,i in outputs.items()},'goals':{n:term(f)for n,f in goals.items()},'conditions':{n:[[term(x),term(y)]for x,y in sorted(ass,key=repr)]for n,ass in conditions.items()}}
# Reuse the independent reconstruction code, exposing branch conditions explicitly.
parsed=ast.parse(transport_source)
verifier=next(n for n in parsed.body if isinstance(n,ast.FunctionDef)and n.name=='verify')
code=ast.unparse(verifier).replace('def verify(cert, expected):','def verify(cert, expected, conditions):')
code=code.replace("ass = {(a, b), (v, a), (v, b)} if name.endswith('generic') else set()",'ass = conditions[name]')
assert 'ass = conditions[name]'in code
exec(compile(code,'independent-hilbert-verifier','exec'))
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();print(json.dumps({"uncompressed_bytes":len(raw),"nodes":len(ns)}),flush=True);assert len(raw)<12_000_000
restored=json.loads(raw)
assert restored['conditions']==cert['conditions']
counts=verify(restored,goals,conditions)
wrong=dict(goals);wrong['Bin_spec_d_eq_a']=N(wrong['Bin_spec_d_eq_a'])
try:verify(json.loads(raw),wrong,conditions)
except AssertionError:pass
else:raise AssertionError('altered goal accepted')
weakened={n:set(a)for n,a in conditions.items()};weakened['Bin_spec_generic'].remove((v,d))
try:verify(json.loads(raw),goals,weakened)
except AssertionError:pass
else:raise AssertionError('missing necessary freshness accepted')
packed=gzip.compress(raw,mtime=0);assert len(packed)<2_000_000
assert verify(json.loads(gzip.decompress(packed)),goals,conditions)==counts
(H/'neighborhood-specialization-certificate.json.gz').write_bytes(packed)
result={'status':'PASS','nodes':len(ns),'uncompressed_bytes':len(raw),'stored_bytes':len(packed),'sha256':hashlib.sha256(packed).hexdigest(),'uncompressed_sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(outputs),'guard_checks':counts,'resources':sorted({n[0]for n in ns}),'uniform_coverage':'For v distinct from d,a,b, split a=b versus a!=b; in latter split d=a,d=b,or d distinct from both. For alpha, v=w is identity; otherwise both probes must avoid a,b. All required numerical cases are represented.','scope':'Linked schematic Hilbert proof with structural native-code guard checks. K/S/DNE are retained derived interfaces. Not a Lean/Rocq certificate or full K/ZFC endpoint.','negative_controls':['altered endpoint rejected','necessary freshness condition removal rejected']}
(H/'neighborhood-specialization-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
