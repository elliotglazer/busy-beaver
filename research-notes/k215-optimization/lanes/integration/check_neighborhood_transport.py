"""Small linked no-G Hilbert certificate for primitive E to neighborhood equality.
All final nodes use closed GEN, MP, retained rows, SafeSeed and K/S/DNE.
This is a Python research checker, not a Lean/Rocq kernel certificate.
"""
from pathlib import Path
import importlib.util,json,hashlib
from functools import lru_cache
H=Path(__file__).resolve().parent
L=H.parent
s=importlib.util.spec_from_file_location('builder',L/'logical-basis/upstream_check_derivation.py')
u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
I,Q,R,E,N,Ex=u.I,u.Q,u.R,u.E,u.N,u.Ex
And=lambda p,q:N(I(p,N(q)))
Iff=lambda p,q:And(I(p,q),I(q,p))
def sr(b,k,m):return Q(b,I(Q(b,I(R(b,k),m)),m))
def sc(a,b,k,m):
    sub=Q(k,I(R(k,a),R(k,b)))
    rr=Q(a,I(sub,sr(b,k,m)))
    return Q(b,I(R(b,k),N(Q(a,I(rr,m)))))
def seed(a,b,c):
    core=Q(c,I(sc(a,b,c,c),N(sr(b,c,c))))
    return N(I(I(E(a,b),Q(c,E(a,b))),I(I(R(a,b),Q(c,R(a,b))),core)))
base_ax=u.ax_formula
def ax(name,ar):
    if name=='DNE':x,=ar;return I(N(N(x)),x)
    if name=='rho3':a,b,d=ar;return I(E(a,b),I(R(d,a),R(d,b)))
    if name=='rho4':i,j,x=ar;return I(Q(i,Q(j,x)),Q(j,Q(i,x)))
    if name=='rho5':a,b,d=ar;return I(E(d,a),I(R(d,b),R(a,b)))
    if name=='SafeSeed':return seed(*ar)
    assert name in ('K','S','rho1','rho2','rho6')
    return base_ax(name,ar)
u.ax_formula=ax

def and_intro(p,q):
    h=u.hyp(I(u.form(p),N(u.form(q))))
    return u.ded(h,u.mp(u.mp(h,p),q))
def compose(p,q):
    a,b=u.form(p)[1:];assert u.form(q)[1]==b
    h=u.hyp(a);return u.ded(h,u.mp(q,u.mp(p,h)))
def eq_vac(a,b,v):
    delta=I(E(a,b),Q(v,E(a,b)));rel=I(R(a,b),Q(v,R(a,b)))
    core=Q(v,I(sc(a,b,v,v),N(sr(b,v,v))))
    hn=u.hyp(N(delta));hd=u.hyp(delta)
    tail=u.mp(u.efq(I(rel,core)),u.mp(hn,hd))
    nn=u.ded(hn,u.mp(u.ax('SafeSeed',a,b,v),u.ded(hd,tail)))
    return u.mp(u.ax('DNE',delta),nn)

a,b,v=map(u.P,('a','b','v'))
dep=L/'equality-seed/combined-certificate.json'
raw=dep.read_bytes();assert hashlib.sha256(raw).hexdigest()=='3dc6199b3b476ce91ea8b584027de540a90b85efc606fb56d4bb21a39d8df161'
c=json.loads(raw);ts=[]
for row in c['terms']:
    if row[0]=='parameter':ts.append({'a':a,'b':b,'d':v}[row[1]])
    elif row[0]=='zero':ts.append(('zero',))
    else:ts.append((row[0],*[ts[i]for i in row[1:]]))
want=['reverse_first_generic','reverse_second_generic'];need=set();todo=[c['outputs'][k]for k in want]
while todo:
    i=todo.pop()
    if i not in need:need.add(i);todo.extend(c['nodes'][i][2])
linked={}
for i in sorted(need):
    rule,f,ps,ar=c['nodes'][i]
    linked[i]=u.put(rule,ts[f],tuple(linked[k]for k in ps),tuple(ts[k]for k in ar))
rev1,rev2=[linked[c['outputs'][k]]for k in want]
assert u.form(rev1)==I(E(a,b),I(R(b,v),R(a,v)))
assert u.form(rev2)==I(E(a,b),I(R(v,b),R(v,a)))

def parts(v,a,b):return Q(v,Iff(R(v,a),R(v,b))),Q(v,Iff(R(a,v),R(b,v)))
def ev(v,a,b):return And(*parts(v,a,b))
he=u.hyp(E(a,b))
incoming=and_intro(u.mp(u.ax('rho3',a,b,v),he),u.mp(rev2,he))
outgoing=and_intro(u.mp(u.ax('rho5',b,v,a),he),u.mp(rev1,he))
pin=u.ded(he,incoming);pout=u.ded(he,outgoing)
h=u.hyp(E(a,b));qh=u.mp(eq_vac(a,b,v),h)
p=u.mp(u.normal(v,pin),qh);q=u.mp(u.normal(v,pout),qh)
transport=u.ded(h,and_intro(p,q))
assert u.form(transport)==I(E(a,b),ev(v,a,b))
existential=u.mp(u.existential_mono(a,transport),u.ax('rho1',a,b))
refl_in=u.gen(v,and_intro(u.ident(R(v,a)),u.ident(R(v,a))))
refl_out=u.gen(v,and_intro(u.ident(R(a,v)),u.ident(R(a,v))))
refl=and_intro(refl_in,refl_out)
diagonal=u.mp(u.ax('K',ev(v,a,a),E(a,a)),refl)
ex_diagonal=u.mp(u.existential_mono(a,diagonal),u.ax('rho1',a,a))
outputs={'E_to_Ev_generic':transport,'exists_Ev_generic':existential,'E_to_Ev_diagonal':diagonal,'exists_Ev_diagonal':ex_diagonal}
goals={'E_to_Ev_generic':I(E(a,b),ev(v,a,b)),'exists_Ev_generic':Ex(a,ev(v,a,b)),'E_to_Ev_diagonal':I(E(a,a),ev(v,a,a)),'exists_Ev_diagonal':Ex(a,ev(v,a,a))}
assert u.validate()
need=set();todo=list(outputs.values())
while todo:
    i=todo.pop()
    if i not in need:need.add(i);todo.extend(u.nodes[i]['parents'])
order=sorted(need);ids={k:j for j,k in enumerate(order)};terms=[];ti={}
def term(t):
    if t in ti:return ti[t]
    row=list(t)if t[0]in ('zero','parameter')else[t[0],*[term(x)for x in t[1:]]]
    i=len(terms);terms.append(row);ti[t]=i;return i
ns=[]
for i in order:
    n=u.nodes[i];assert not n['open']
    ns.append([n['rule'],term(n['formula']),[ids[k]for k in n['parents']],[term(x)for x in n['args']]])
cert={'format':'shared-formula-hilbert-v1','terms':terms,'nodes':ns,'outputs':{k:ids[i]for k,i in outputs.items()},'goals':{k:term(f)for k,f in goals.items()}}

# Independent verifier and independent axiom constructors.
def verify(cert,expected):
    ts=[]
    for row in cert['terms']:
        ts.append(tuple(row)if row[0]in('zero','parameter')else(row[0],*[ts[i]for i in row[1:]]))
    ii=lambda x,y:('I',x,y);qq=lambda x,y:('Q',x,y);rr=lambda x,y:('R',x,y);ee=lambda x,y:('E',x,y)
    ff=rr(('zero',),('zero',));nn=lambda x:ii(x,ff);ex=lambda i,x:nn(qq(i,nn(x)))
    def rebuild(rule,args):
        if rule=='K':x,y=args;return ii(x,ii(y,x))
        if rule=='S':x,y,z=args;return ii(ii(x,ii(y,z)),ii(ii(x,y),ii(x,z)))
        if rule=='DNE':x,=args;return ii(nn(nn(x)),x)
        if rule=='rho1':i,x=args;return ex(i,ee(i,x))
        if rule=='rho2':i,x,y=args;return ii(qq(i,ii(x,y)),ii(qq(i,x),qq(i,y)))
        if rule=='rho3':x,y,z=args;return ii(ee(x,y),ii(rr(z,x),rr(z,y)))
        if rule=='rho4':i,j,x=args;return ii(qq(i,qq(j,x)),qq(j,qq(i,x)))
        if rule=='rho5':x,y,z=args;return ii(ee(z,x),ii(rr(z,y),rr(x,y)))
        if rule=='rho6':i,x=args;return ii(ex(i,qq(i,x)),x)
        assert rule=='SafeSeed';x,y,m=args
        request=qq(y,ii(qq(y,ii(rr(y,m),m)),m))
        subset=qq(m,ii(rr(m,x),rr(m,y)))
        closure=qq(y,ii(rr(y,m),nn(qq(x,ii(qq(x,ii(subset,request)),m)))))
        return nn(ii(ii(ee(x,y),qq(m,ee(x,y))),ii(ii(rr(x,y),qq(m,rr(x,y))),qq(m,ii(closure,nn(request))))))
    done=[]
    for k,(rule,f,ps,ar)in enumerate(cert['nodes']):
        assert all(0<=i<k for i in ps);f=ts[f];args=[ts[i]for i in ar]
        if rule=='mp':assert not args and len(ps)==2 and done[ps[0]]==ii(done[ps[1]],f)
        elif rule=='gen':assert len(ps)==len(args)==1 and f==qq(args[0],done[ps[0]])
        else:assert not ps and f==rebuild(rule,args)
        done.append(f)
    @lru_cache(None)
    def positive(t):return t[0]in('R','Q','E','succ')or t[0]=='I'and any(positive(x)for x in t[1:])
    @lru_cache(None)
    def bound(outer,inner):
        if outer==inner:return 0
        if outer[0]not in('I','R','Q','E','succ'):return -1
        strict=outer[0]!='I'or any(positive(x)for x in outer[1:])
        for child in outer[1:]:
            b=bound(child,inner)
            if b>=0:return max(b,int(strict))
        return -1
    def unequal(x,y,ass):return (x,y)in ass or(y,x)in ass or bound(x,y)==1 or bound(y,x)==1
    counts={}
    for name,k in cert['outputs'].items():
        assert done[k]==expected[name]==ts[cert['goals'][name]]
        ass={(a,b),(v,a),(v,b)}if name.endswith('generic')else set()
        need=set();todo=[k];guards=0
        while todo:
            j=todo.pop()
            if j in need:continue
            need.add(j);rule,_,ps,ar=cert['nodes'][j];todo.extend(ps)
            if rule=='SafeSeed':
                x,y,m=[ts[i]for i in ar];assert unequal(m,x,ass)and unequal(m,y,ass);guards+=2
        counts[name]=guards
    assert not unequal(a,a,set())
    return counts
serialized=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(serialized)<2_000_000
counts=verify(json.loads(serialized),goals)
wrong=dict(goals);wrong['E_to_Ev_generic']=I(E(a,b),N(ev(v,a,b)))
try:verify(json.loads(serialized),wrong)
except AssertionError:pass
else:raise AssertionError('altered endpoint accepted')
(H/'neighborhood-transport-certificate.json').write_bytes(serialized)
result={'status':'PASS','nodes':len(ns),'bytes':len(serialized),'sha256':hashlib.sha256(serialized).hexdigest(),'source_dependency_sha256':hashlib.sha256(raw).hexdigest(),'outputs':list(outputs),'guard_checks':counts,'resources':sorted({n[0]for n in ns}),'generic_side_conditions':'a != b; v != a,b','diagonal_side_conditions':'none','interpretation':'Cases a=b and a!=b prove E(a,b)->Ev(v,a,b) and exists_a Ev(v,a,b) for any v different from a,b. Taking v=a+b+1 gives the fixed Eind witness interface. Parameter substitution is a proof-generator operation; every leaf is rechecked after substitution.','scope':'Python-replayed finite Hilbert certificate including prior reverse proof, with structural numeric guard proofs. K/S/DNE remain proved interfaces of retained rho8. No new kernel certificate or completed K/ZFC endpoint claim.','negative_controls':['altered final conclusion rejected','identical-term freshness rejected']}
(H/'neighborhood-transport-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
