"""Independent nonexpanding reader for the pinned native atom-alpha certificate."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,hashlib,copy
ROOT=Path(__file__).resolve().parents[3]
L=ROOT/'lanes/logical-basis/bb195-metatheory'
PIN='651d85d614c0a98e5a39c0b96d82d301ab79b9bc4ba72a7d277019a924082bb1'
BASEPIN='7ef4ad6ec1af6adb910899c944f97e950fd552192de08c88f409f1bac8f6e236'
SOURCEPIN='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
def readpin(path,pin):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
    return json.loads(raw)
C=readpin(L/'native-atom-alpha-certificate.json',PIN)
B=readpin(L/'native-distribution-template-certificate.json',BASEPIN)
assert C['terms'][:len(B['terms'])]==B['terms']
assert C['templates'][:len(B['templates'])]==B['templates']
assert hashlib.sha256((ROOT/'lanes/q-machine/viable-alternative/q-full219/source.sites.json').read_bytes()).hexdigest()==SOURCEPIN
# Construct the expected source formula independently of the price artifact.
def tree(k,a,b):return [k,a,b]
def NI(a):return tree('I',a,'F')
def AI(a,b):return NI(tree('I',a,NI(b)))
def EXI(x,a):return NI(tree('Q',x,NI(a)))
def expected_gate(a,b,c):
    z=tree('E',a,b);u=tree('R',a,b)
    X=tree('R',z,u);Y=tree('I',tree('R',a,u),tree('E',u,b))
    theory=EXI(z,tree('Q',u,AI(tree('I',Y,X),tree('I',X,Y))))
    eq=tree('I',tree('E',a,b),tree('Q',c,tree('E',a,b)))
    mem=tree('I',tree('R',a,b),tree('Q',c,tree('R',a,b)))
    return NI(tree('I',eq,tree('I',mem,NI(theory))))
review=json.loads((ROOT/'lanes/k-schema/viable-alternative/q219-logical-delta-audit.json').read_text())
r=review['packages']['219']
assert r['source_sha256']==SOURCEPIN and r['parsed_exact_expected_forms'] and r['canonical_word_and_cfg_equal']
assert r['expected_forms'][1]==expected_gate('a','b','c')

def check(cert):
    assert cert['format']=='finite-native-alpha-templates-v1' and cert['source_pin']==SOURCEPIN
    terms=cert['terms'];pool={tuple(t):i for i,t in enumerate(terms)}
    assert len(pool)==len(terms)
    support=[]
    for i,t in enumerate(terms):
        if t[0]=='VAR':
            assert len(t)==3 and all(isinstance(x,str) for x in t[1:]);support.append(frozenset([i]))
        elif t[0]=='NUM':
            assert len(t)==2 and type(t[1]) is int and t[1]>=0;support.append(frozenset())
        else:
            assert t[0] in ('I','Q','R','E') and len(t)==3
            assert all(type(x) is int and 0<=x<i for x in t[1:])
            support.append(support[t[1]]|support[t[2]])
    def build(k,a,b):return pool[(k,a,b)]
    one=pool[('NUM',1)]
    def neg(a):return build('I',a,one)
    def ex(x,a):return neg(build('Q',x,neg(a)))
    def inject(ast,env):
        if isinstance(ast,str):return one if ast=='F' else env[ast]
        return build(ast[0],inject(ast[1],env),inject(ast[2],env))
    def descend(t,path):
        for side in path:
            assert side in 'LR' and terms[t][0]=='I'
            t=terms[t][1 if side=='L' else 2]
        return t
    def order_proof(u,a,w,assumptions):
        if w[0]=='path':
            assert len(w)==2 and descend(a,w[1])==u
        else:
            assert w[0]=='guard' and len(w)==4 and type(w[1]) is int and 0<=w[1]<len(assumptions)
            left,right=assumptions[w[1]]
            assert descend(left,w[2])==u and descend(a,w[3])==right
    def neq(u,v,assumptions):
        return u!=v and frozenset((u,v)) in assumptions
    proved={};counts=Counter();sizes={};maxdepth={}
    for schema in cert['templates']:
        name=schema['name'];assert name not in proved
        pars=schema['parameters'];assert len(pars)==len(set(pars)) and all(terms[x][0]=='VAR' for x in pars)
        allowed=set(pars);lt=schema['guards'];ne=schema.get('disequalities',[])
        for pair in lt+ne:
            assert len(pair)==2 and all(support[t]<=allowed for t in pair)
        ne_set={frozenset(pair) for pair in ne}
        assert all(len(s)==2 for s in ne_set)
        def scoped(t):assert type(t) is int and 0<=t<len(terms) and support[t]<=allowed
        scoped(schema['output'])
        rows=[];rs=[];rd=[]
        for j,row in enumerate(schema['proof']):
            kind=row['rule'];args=row['args'];scoped(row['formula']);counts[kind]+=1
            if kind=='CALL':
                target,actual,ws=args;assert target in proved
                old=proved[target];assert len(actual)==len(old['parameters']) and len(ws)==len(old['guards'])
                for t in actual:scoped(t)
                mapping=dict(zip(old['parameters'],actual))
                @lru_cache(None)
                def inst(t):
                    if t in mapping:return mapping[t]
                    z=terms[t]
                    return build(z[0],inst(z[1]),inst(z[2])) if z[0] in ('I','Q','R','E') else t
                for (u,a),w in zip(old['guards'],ws):order_proof(inst(u),inst(a),w,lt)
                for u,v in old.get('disequalities',[]):assert neq(inst(u),inst(v),ne_set)
                result=inst(old['output']);size=sizes[target];depth=maxdepth[target]
            elif kind=='MP':
                assert len(args)==2 and all(type(t) is int and 0<=t<j for t in args)
                major,minor=args;form=terms[rows[major]]
                assert form[0]=='I' and form[1]==rows[minor]
                result=form[2];size=1+rs[major]+rs[minor];depth=1+max(rd[major],rd[minor])
            elif kind=='GEN':
                assert len(args)==2;v,prior=args;scoped(v)
                assert type(prior) is int and 0<=prior<j
                result=build('Q',v,rows[prior]);size=1+rs[prior];depth=1+rd[prior]
            else:
                assert kind in ('R8','H1','H2','H4','H5','H6','SYM','GATE')
                for t in (args[:4] if kind=='R8' else args):scoped(t)
                I=lambda a,b:build('I',a,b)
                Q=lambda a,b:build('Q',a,b)
                R=lambda a,b:build('R',a,b)
                E=lambda a,b:build('E',a,b)
                if kind=='R8':
                    a,b,c,u,w=args;order_proof(u,a,w,lt)
                    result=I(I(I(c,u),a),I(I(a,c),I(b,c)))
                elif kind=='H1':
                    x,A=args;result=I(ex(x,Q(x,A)),A)
                elif kind=='H2':
                    x,y,A=args;result=I(Q(x,Q(y,A)),Q(y,Q(x,A)))
                elif kind=='H4':
                    x,y,z=args;result=I(E(x,y),I(R(z,x),R(z,y)))
                elif kind=='H5':
                    x,y=args;result=ex(x,E(y,x))
                elif kind=='H6':
                    x,A,B=args;result=I(Q(x,A),I(Q(x,I(A,B)),Q(x,B)))
                elif kind=='SYM':
                    x,y=args;result=I(E(x,y),E(y,x))
                else:
                    x,y,z=args;assert neq(z,x,ne_set) and neq(z,y,ne_set)
                    result=inject(expected_gate('a','b','c'),{'a':x,'b':y,'c':z})
                size=depth=1
            assert result==row['formula'],(name,j,kind)
            rows.append(result);rs.append(size);rd.append(depth)
        end=schema['endpoint'];assert type(end) is int and 0<=end<len(rows) and rows[end]==schema['output']
        proved[name]=schema;sizes[name]=rs[end];maxdepth[name]=rd[end]
    assert cert['roots']==['atomAlphaForward','atomAlphaReverse']
    for name in cert['roots']:
        s=proved[name];a,x,y=s['parameters'];assert not s['guards']
        assert {frozenset(t) for t in s['disequalities']}=={frozenset(t) for t in ((a,x),(a,y),(x,y))}
        left=build('Q',x,build('R',a,x));right=build('Q',y,build('R',a,y))
        assert s['output']==build('I',left,right) if name=='atomAlphaForward' else s['output']==build('I',right,left)
    return {'rule_counts':dict(counts),'templates':len(proved),'tree_sizes':{n:sizes[n] for n in cert['roots']},'tree_depths':{n:maxdepth[n] for n in cert['roots']}}
result=check(C)
negatives=[]
for mode in ('freshness','future_call','open_gen','wrong_head5','order_guard','wrong_gate'):
    d=copy.deepcopy(C);last=d['templates'][-1]
    if mode=='freshness':last['disequalities']=last['disequalities'][1:]
    elif mode=='future_call':
        row=next(r for r in last['proof'] if r['rule']=='CALL');row['args'][0]=last['name']
    elif mode=='open_gen':
        row=next(r for r in last['proof'] if r['rule']=='GEN');row['args'][1]=len(last['proof'])
    elif mode=='wrong_head5':
        row=next(r for r in last['proof'] if r['rule']=='H5');row['args'].reverse()
    elif mode=='order_guard':d['templates'][1]['guards']=[]
    else:
        row=next(r for r in last['proof'] if r['rule']=='GATE');row['formula']=last['output']
    try:check(d)
    except (AssertionError,KeyError,IndexError,ValueError):negatives.append(mode)
    else:raise AssertionError(('Bad certificate accepted',mode))
result.update(status='INDEPENDENT_NATIVE_ATOM_ALPHA_PASS',certificate_sha256=PIN,source_sha256=SOURCEPIN,prefix_sha256=BASEPIN,negative_controls=negatives,scope='Symbolic finite native proof-DAG replay with exact guarded Q219 source binding; no flat expansion, kernel or literal runtime proof.')
out=Path(__file__).with_name('native-atom-alpha-independent-review.json')
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
