"""Bounded fused-witness proof core, with explicit previously proved interfaces.
This is a schematic Hilbert check, not a new kernel or full numeric proof.
"""
import ast, hashlib, importlib.util, json, sys, types
from pathlib import Path
sys.dont_write_bytecode = True
BASE=Path(__file__).parent
src=BASE.parent/'logical-basis'/'upstream_check_derivation.py'
s=importlib.util.spec_from_file_location('hilbert',src)
u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
I,Q,R,E,N,Ex=u.I,u.Q,u.R,u.E,u.N,u.Ex

def And(a,b): return N(I(a,N(b)))
def Raw(i,a,b): return N(Q(i,I(a,N(b))))
def free(f):
    if f==u.F or f==u.T: return set()
    if f[0] in ('E','R'): return {f[1],f[2]}
    if f[0]=='I': return free(f[1])|free(f[2])
    if f[0]=='Q': return free(f[2])-{f[1]}
    raise AssertionError(('not a formula',f))
def W(y,a,d): return Raw(y,E(y,a),I(R(d,a),R(d,y)))
old_ax=u.ax_formula

def ax_formula(name,args):
    if name=='DNE':
        a,=args;return I(N(N(a)),a)
    if name=='W': return W(*args)
    if name=='rho5':
        a,b,d=args;return I(E(a,b),I(R(a,d),R(b,d)))
    if name=='FreshVac':
        i,a=args;assert i not in free(a);return I(a,Q(i,a))
    if name=='DerivedT':
        i,a=args;return I(Q(i,a),a)
    if name=='PositiveSeed':
        a,b,c,p=args;assert c==N(p) and c not in free(p)
        assert c not in (a,b)
        return Raw(c,u.clos(a,b,c,p),u.req(b,c,p))
    if name=='ReverseFirst':
        a,b,d=args;assert a!=b and d!=b
        return I(E(a,b),I(R(b,d),R(a,d)))
    if name=='OldReverseSecond':
        y,a,d=args;return I(E(y,a),I(R(d,a),R(d,y)))
    assert name in ('K','S','rho1','rho2','rho6')
    return old_ax(name,args)
u.ax_formula=ax_formula
# Reuse only named function definitions, never execute those modules' top levels.
def load_defs(path,names):
    tree=ast.parse(path.read_text(encoding='utf-8'))
    selected=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
    assert {n.name for n in selected}==set(names)
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(path),'exec'),globals())
load_defs(BASE/'check_modal.py',['compose','contrapose','under_antecedent','negvac'])
c=types.SimpleNamespace(negvac=negvac)
load_defs(BASE/'check_reverse.py',['and_intro','and_left','and_right','exists_dist','exists_vacuous','raw_exists_elim'])
def vac(i,a): return u.ax('FreshVac',i,a)
def exelim(i,a,b,direct):
    return compose(u.existential_mono(i,direct),exists_vacuous(i,b,vac(i,b)))
def raw_to_ex(i,a,b):
    x=I(a,N(b))
    p=contrapose(u.normal(i,u.ax('DNE',x)))
    assert u.form(p)==I(Raw(i,a,b),Ex(i,And(a,b)))
    return p

def ex_to_raw(i,a,b):
    x=I(a,N(b));hx=u.hyp(x)
    dni=u.ded(hx,u.double(hx))
    p=contrapose(u.normal(i,dni))
    assert u.form(p)==I(Ex(i,And(a,b)),Raw(i,a,b))
    return p

def expanded_w(y,a,d):
    return u.mp(raw_to_ex(y,E(y,a),I(R(d,a),R(d,y))),u.ax('W',y,a,d))

def recovered_rho1(y,a,d):
    return u.mp(u.existential_mono(y,and_left(E(y,a),I(R(d,a),R(d,y)))),expanded_w(y,a,d))

def sync(y,a,d):
    assert y not in (a,d)
    eq=E(y,a);ma=R(d,a);my=R(d,y);body=And(eq,I(ma,my));target=And(eq,my)
    hm=u.hyp(ma);hb=u.hyp(body)
    ye=u.mp(and_left(eq,I(ma,my)),hb)
    cond=u.mp(and_right(eq,I(ma,my)),hb)
    direct=u.ded(hm,u.ded(hb,and_intro(ye,u.mp(cond,hm))))
    lift=compose(vac(y,ma),u.normal(y,direct))
    hm2=u.hyp(ma)
    output=u.mp(u.mp(exists_dist(y,body,target),u.mp(lift,hm2)),expanded_w(y,a,d))
    return u.ded(hm2,output)

def core(a,b,d,h):
    assert h not in (a,b,d) and b!=d
    p=And(E(b,h),R(d,b));cidx=N(p)
    ma,mb=R(h,cidx),R(b,cidx)
    req=u.req(b,cidx,p);cl=u.clos(h,b,cidx,p)
    hp=u.hyp(p);hmb=u.hyp(mb)
    eq=u.mp(and_left(E(b,h),R(d,b)),hp)
    gotma=u.mp(u.mp(u.ax('rho5',b,h,cidx),eq),hmb)
    direct=u.ded(hp,u.ded(hmb,gotma))
    rawto=raw_exists_elim(b,p,mb,ma,direct,vac(b,ma))
    reqtoq=u.normal(b,under_antecedent(p,rawto))
    sub=Q(cidx,I(R(cidx,h),R(cidx,b)))
    residual=Q(h,I(sub,req));out=R(d,b)
    pp=u.hyp(p);rr=u.hyp(residual)
    direct2=u.ded(pp,u.ded(rr,u.mp(and_right(E(b,h),out),pp)))
    rawh=raw_exists_elim(h,p,residual,out,direct2,vac(h,out))
    rangeall=u.normal(b,under_antecedent(mb,rawh))
    rangeat=compose(rangeall,u.ax('DerivedT',b,I(mb,out)))
    hc,hr=u.hyp(cl),u.hyp(req)
    eha,eab,mdh=u.hyp(E(h,a)),u.hyp(E(a,b)),u.hyp(R(d,h))
    ex_p=u.mp(sync(b,h,d),mdh)
    ex_ma=u.mp(u.mp(exists_dist(b,p,ma),u.mp(reqtoq,hr)),ex_p)
    ma_p=u.mp(exists_vacuous(b,ma,vac(b,ma)),ex_ma)
    m_ac=u.mp(u.mp(u.ax('rho5',h,a,cidx),eha),ma_p)
    m_bc=u.mp(u.mp(u.ax('rho5',a,b,cidx),eab),m_ac)
    got=u.mp(u.mp(rangeat,hc),m_bc)
    target=I(E(h,a),I(E(a,b),I(R(d,h),out)))
    direct3=u.ded(hc,u.ded(hr,u.ded(eha,u.ded(eab,u.ded(mdh,got)))))
    assert u.form(direct3)==I(cl,I(req,target))
    se=u.ax('PositiveSeed',h,b,cidx,p)
    return u.mp(raw_exists_elim(cidx,cl,req,target,direct3,vac(cidx,target)),se)

def generic(a,b,d,h):
    cp=core(a,b,d,h);body=And(E(h,a),R(d,h));target=I(E(a,b),R(d,b))
    hb=u.hyp(body);he=u.hyp(E(a,b))
    eha=u.mp(and_left(E(h,a),R(d,h)),hb)
    mdh=u.mp(and_right(E(h,a),R(d,h)),hb)
    got=u.mp(u.mp(u.mp(cp,eha),he),mdh)
    direct=u.ded(hb,u.ded(he,got))
    rule=exelim(h,body,target,direct)
    he2=u.hyp(E(a,b));hma=u.hyp(R(d,a))
    eb=u.mp(sync(h,a,d),hma)
    return u.ded(he2,u.ded(hma,u.mp(u.mp(rule,eb),he2)))

def old_to_new(y,a,d):
    eq=E(y,a);cond=I(R(d,a),R(d,y));he=u.hyp(eq)
    direct=u.ded(he,and_intro(he,u.mp(u.ax('OldReverseSecond',y,a,d),he)))
    ex=u.mp(u.existential_mono(y,direct),u.ax('rho1',y,a))
    return u.mp(ex_to_raw(y,eq,cond),ex)

a,b,d,h=map(u.P,('a','b','d','h'))
outputs={'recovered_rho1':recovered_rho1(b,a,d),'synchronized_E':sync(b,a,d),'rho3_generic':generic(a,b,d,h)}
pdiag=generic(a,b,a,h)
he=u.hyp(E(a,b));hm=u.hyp(R(b,a))
aa=u.mp(u.mp(u.ax('ReverseFirst',a,b,a),he),hm)
ab=u.mp(u.mp(pdiag,he),aa)
bb=u.mp(u.mp(u.ax('rho5',a,b,b),he),ab)
outputs['rho3_d_equals_b']=u.ded(he,u.ded(hm,bb))
outputs['rho3_a_equals_b']=u.mp(u.ax('K',I(R(d,a),R(d,a)),E(a,a)),u.ident(R(d,a)))
outputs['old_to_exact_W']=old_to_new(b,a,d)
expected={'recovered_rho1':Ex(b,E(b,a)),'synchronized_E':I(R(d,a),Ex(b,And(E(b,a),R(d,b)))),'rho3_generic':I(E(a,b),I(R(d,a),R(d,b))),'rho3_d_equals_b':I(E(a,b),I(R(b,a),R(b,b))),'rho3_a_equals_b':I(E(a,a),I(R(d,a),R(d,a))),'old_to_exact_W':W(b,a,d)}
assert u.validate()
for name,node in outputs.items():
    assert u.form(node)==expected[name] and not u.nodes[node]['open']


# Store all terms once, then replay using a separate formula/rule table.
terms=[];term_index={}
def term_id(t):
    if t in term_index:return term_index[t]
    if isinstance(t,tuple): item={'tuple':[term_id(x) for x in t]}
    else:item={'atom':t}
    k=len(terms);terms.append(item);term_index[t]=k;return k
packed=[]
for n in u.nodes:
    packed.append({'rule':n['rule'],'f':term_id(n['formula']),'parents':list(n['parents']),
                   'args':[{'hyp':x} if n['rule']=='hyp' else {'term':term_id(x)} for x in n['args']],
                   'open':sorted(n['open'])})
artifact={'format':'shared-ast-hilbert-1','terms':terms,'nodes':packed,
          'outputs':{k:{'node':v,'formula':term_id(expected[k])} for k,v in outputs.items()},
          'scope':'Core derivation relative to explicitly listed previously derived interfaces; not a full primitive expansion.'}
# In-memory data has been serialized and parsed before independent replay.
encoded=(json.dumps(artifact,separators=(',',':'))+'\n').encode()
stored=json.loads(encoded)

def replay(record):
    tt=[]
    for k,t in enumerate(record['terms']):
        if 'atom' in t:tt.append(t['atom'])
        else:
            assert all(0<=j<k for j in t['tuple']);tt.append(tuple(tt[j] for j in t['tuple']))
    def imp(a,b):return ('I',a,b)
    def allq(i,a):return ('Q',i,a)
    def rel(a,b):return ('R',a,b)
    def eq(a,b):return ('E',a,b)
    ff=rel(('zero',),('zero',))
    def neg(a):return imp(a,ff)
    def exists(i,a):return neg(allq(i,neg(a)))
    def raw(i,a,b):return neg(allq(i,imp(a,neg(b))))
    def fv(f):
        if f==ff or f==('zero',):return set()
        if f[0] in ('E','R'):return {f[1],f[2]}
        if f[0]=='I':return fv(f[1])|fv(f[2])
        assert f[0]=='Q';return fv(f[2])-{f[1]}
    def schema(rule,a):
        if rule=='K':x,y=a;return imp(x,imp(y,x))
        if rule=='S':
            x,y,z=a;return imp(imp(x,imp(y,z)),imp(imp(x,y),imp(x,z)))
        if rule=='DNE':x,=a;return imp(neg(neg(x)),x)
        if rule=='rho1':i,b=a;return exists(i,eq(i,b))
        if rule=='rho2':i,x,y=a;return imp(allq(i,imp(x,y)),imp(allq(i,x),allq(i,y)))
        if rule=='rho5':x,y,d=a;return imp(eq(x,y),imp(rel(x,d),rel(y,d)))
        if rule=='rho6':i,x=a;return imp(exists(i,allq(i,x)),x)
        if rule=='W':y,x,d=a;return raw(y,eq(y,x),imp(rel(d,x),rel(d,y)))
        if rule=='FreshVac':
            i,x=a;assert i not in fv(x);return imp(x,allq(i,x))
        if rule=='DerivedT':i,x=a;return imp(allq(i,x),x)
        if rule=='PositiveSeed':
            x,y,c,p=a;assert c==neg(p) and c not in fv(p) and c not in (x,y)
            rq=allq(y,imp(p,raw(y,p,rel(y,c))))
            su=allq(c,imp(rel(c,x),rel(c,y)))
            cl=allq(y,imp(rel(y,c),raw(x,p,allq(x,imp(su,rq)))))
            return raw(c,cl,rq)
        if rule=='ReverseFirst':
            x,y,d=a;assert x!=y and d!=y;return imp(eq(x,y),imp(rel(y,d),rel(x,d)))
        if rule=='OldReverseSecond':
            y,x,d=a;return imp(eq(y,x),imp(rel(d,x),rel(d,y)))
        raise AssertionError(('forbidden',rule))
    checked=[];guards=0
    for k,n in enumerate(record['nodes']):
        r=n['rule'];f=tt[n['f']];ps=n['parents'];op=set(n['open'])
        assert all(0<=j<k for j in ps)
        aa=[x['hyp'] if 'hyp' in x else tt[x['term']] for x in n['args']]
        if r=='hyp':assert aa==[k] and op=={k} and not ps;deps=set()
        elif r=='mp':
            assert len(ps)==2
            p,q=(checked[j] for j in ps)
            assert p[0]==imp(q[0],f) and op==p[1]|q[1];deps=p[2]|q[2]
        elif r=='gen':
            assert len(ps)==1 and len(aa)==1
            p=checked[ps[0]];assert not p[1] and not op and f==allq(aa[0],p[0]);deps=p[2]
        else:
            assert not ps and not op and f==schema(r,aa);deps={r}
            if r in ('FreshVac','PositiveSeed','ReverseFirst'):guards+=1
        checked.append((f,op,deps))
    found={}
    for name,e in record['outputs'].items():
        f,op,deps=checked[e['node']]
        assert f==tt[e['formula']] and not op
        if name!='old_to_exact_W':assert not deps&{'rho1','rho3','OldReverseSecond','G'}
        found[name]=sorted(deps)
    return found,guards

dependencies,guards=replay(stored)
# Corruption controls: reject a changed output, a non-premiseless GEN and removed freshness.
import copy
bad=copy.deepcopy(stored)
bad['outputs']['rho3_generic']['formula']=term_id(u.F)
# ff is already interned by every use of negation, so the stored index exists.
try:replay(bad)
except (AssertionError,IndexError):changed_goal=True
else:raise AssertionError('changed goal accepted')
bad=copy.deepcopy(stored)
gi=next(i for i,n in enumerate(bad['nodes']) if n['rule']=='gen')
bad['nodes'][gi]['open']=[0]
try:replay(bad)
except AssertionError:bad_gen=True
else:raise AssertionError('open GEN accepted')
# Change a genuinely required fresh label to an endpoint in a FreshVac leaf.
bad=copy.deepcopy(stored)
fi=next(i for i,n in enumerate(bad['nodes']) if n['rule']=='FreshVac' and u.nodes[i]['args'][1][0]=='R')
atom=u.nodes[fi]['args'][1];bad['nodes'][fi]['args'][0]['term']=term_index[atom[1]]
try:replay(bad)
except AssertionError:bad_fresh=True
else:raise AssertionError('missing freshness accepted')

# Bounded sanity check of the symbolic guard argument in current PA coding.
# For every natural input, h=max+1; E(b,h)>h; every N(x)=I(x,1)>x.
# Therefore P=And(E(b,h),R(d,b))>h and c=N(P)>P>h>a,b,d.
def pair(x,y):return (x+y)*(x+y+1)//2+y
def ni(x,y):return 4*pair(x,y)
def nn(x):return ni(x,1)
def ne(x,y):return 4*pair(x,y)+3
def nr(x,y):return 4*pair(y,x)+1  # PA stores container first
numeric_cases=0
for av in range(7):
    for bv in range(7):
        for dv in range(7):
            hv=max(av,bv,dv)+1
            pv=nn(ni(ne(bv,hv),nn(nr(dv,bv))))
            cv=nn(pv)
            assert cv>pv>hv>max(av,bv,dv)
            # At least one of these branches covers every original rho3 triple.
            assert av==bv or dv!=bv or (av!=bv and dv==bv)
            numeric_cases+=1

sources={str(p.relative_to(BASE.parent.parent)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [src,BASE/'check_modal.py',BASE/'check_reverse.py',BASE/'fused-witness-recovery.txt',BASE/'combined-certificate.json',BASE/'check_combined.py',BASE/'safe-conversion-certificate.json',BASE/'check_safe_conversion.py']}
result={'status':'SCHEMATIC_CORE_CHECKED','nodes':len(u.nodes),'term_nodes':len(terms),'bytes':len(encoded),'sha256':hashlib.sha256(encoded).hexdigest(),
 'closed_outputs':dependencies,'checked_structural_guards':guards,'gen_only_closed':True,
 'output_guards':{'recovered_rho1':'none; all y/a/d collisions allowed','synchronized_E':'b != a and b != d','rho3_generic':'b != d; h=max(a,b,d)+1','rho3_d_equals_b':'a != b; h=max(a,b)+1','rho3_a_equals_b':'none; the displayed endpoints coincide','old_to_exact_W':'none; all y/a/d collisions allowed'},
 'negative_controls':{'changed_goal_rejected':changed_goal,'open_gen_rejected':bad_gen,'missing_freshness_rejected':bad_fresh},
 'prior_interfaces':{
 'DNE':'Existing dominated-rho8 propositional calibration; depends on retained rho6 for EFQ, no rho3.',
 'FreshVac':'Structural vacuity from Delta/V, retained rho2/rho4/rho6; each actual free-label exclusion is checked here.',
 'DerivedT':'Prior same-label K-request/DIAMOND proof, rho3-free; replace its rho1 leaves by recovered_rho1.',
 'PositiveSeed':'Existing safe-negative to positive core conversion at the SAME private label c=N(P).',
 'ReverseFirst':'Prior reverse_first_generic reachable subproof in combined-certificate.json; rho3-free, substitute recovered rho1.',
 'OldReverseSecond':'Used only for old-to-new direction; the complete old K214 calculus may use rho3.'},
 'numeric_guard_sanity_cases':numeric_cases,
 'numeric_instance_contract':'Generic branch b!=d; choose h=max(a,b,d)+1. P=And(E(b,h),R(d,b)); private c=N(P) exceeds h,a,b,d under current native constructors. d=b,a!=b branch uses reverse_first(a,b,a); a=b branch is identity. No self-label alpha-renaming is used.',
 'sources':sources,
 'scope':'Finite Hilbert derivation core relative to named proved interfaces. Not a full primitive expansion, Lean/Rocq kernel proof, numerical source proof, or machine-size claim.'}
(BASE/'fused-witness-certificate.json').write_bytes(encoded)
(BASE/'fused-witness-result.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:result[k] for k in ('status','nodes','term_nodes','bytes','sha256','checked_structural_guards')}))
