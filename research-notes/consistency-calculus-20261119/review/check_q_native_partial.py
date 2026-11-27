"""Root-owned finite replay with explicit expected endpoints and native heads.
No imported proof builder, assumed substitution rule, gate, UI or symmetry.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import copy,hashlib,json

ROOT=Path(__file__).resolve().parent
FILE=ROOT.parent/'q/reversed-cadj-native-partial.json'

def check(cert):
    terms=cert['terms'];pool={tuple(t):i for i,t in enumerate(terms)}
    assert len(pool)==len(terms)
    support=[]
    for i,t in enumerate(terms):
        if t[0]=='VAR':
            assert len(t)==3 and all(isinstance(s,str) for s in t[1:])
            support.append({i})
        elif t[0]=='NUM':
            assert len(t)==2 and type(t[1]) is int and t[1]>=0
            support.append(set())
        else:
            assert len(t)==3 and t[0] in ('I','Q','R','E')
            assert all(type(x) is int and 0<=x<i for x in t[1:])
            support.append(support[t[1]]|support[t[2]])
    def make(op,a,b):return pool[op,a,b]
    I=lambda a,b:make('I',a,b)
    Q=lambda a,b:make('Q',a,b)
    R=lambda a,b:make('R',a,b)
    E=lambda a,b:make('E',a,b)
    F=pool['NUM',1]
    N=lambda a:I(a,F)
    EX=lambda v,a:N(Q(v,N(a)))
    AND=lambda a,b:N(I(a,N(b)))
    def descend(t,path):
        assert isinstance(path,str)
        for c in path:
            assert c in 'LR' and terms[t][0]=='I'
            t=terms[t][1 if c=='L' else 2]
        return t
    def order(u,a,w,guards):
        if w[0]=='path':
            assert len(w)==2 and descend(a,w[1])==u
        else:
            assert w[0]=='guard' and len(w)==4
            assert type(w[1]) is int and 0<=w[1]<len(guards)
            lo,hi=guards[w[1]]
            assert descend(lo,w[2])==u and descend(a,w[3])==hi
    done={};counts=Counter();sizes={}
    for schema in cert['templates']:
        name=schema['name'];pars=schema['parameters'];guards=schema['guards']
        assert name not in done and len(pars)==len(set(pars))
        assert all(terms[p][0]=='VAR' for p in pars)
        assert schema.get('disequalities',[])==[]
        def scoped(t):
            assert type(t) is int and 0<=t<len(terms) and support[t]<=set(pars)
        for u,a in guards:scoped(u);scoped(a)
        output=[];weight=[]
        for j,row in enumerate(schema['proof']):
            rule,args=row['rule'],row['args'];scoped(row['formula']);counts[rule]+=1
            if rule=='CALL':
                target,actual,witnesses=args;assert target in done
                old=done[target];assert len(actual)==len(old['parameters'])
                for a in actual:scoped(a)
                mapping=dict(zip(old['parameters'],actual))
                @lru_cache(None)
                def subst(t):
                    if t in mapping:return mapping[t]
                    z=terms[t]
                    return make(z[0],subst(z[1]),subst(z[2])) if z[0] in ('I','Q','R','E') else t
                assert len(witnesses)==len(old['guards'])
                for (u,a),w in zip(old['guards'],witnesses):order(subst(u),subst(a),w,guards)
                expected=subst(old['output']);size=sizes[target]
            elif rule=='MP':
                assert len(args)==2 and all(type(n) is int and 0<=n<j for n in args)
                major,minor=args;p=terms[output[major]]
                assert p[0]=='I' and p[1]==output[minor]
                expected=p[2];size=weight[major]+weight[minor]+1
            elif rule=='GEN':
                assert len(args)==2;v,prior=args;scoped(v)
                assert type(prior) is int and 0<=prior<j
                expected=Q(v,output[prior]);size=weight[prior]+1
            else:
                assert rule in ('R8','H1','H4','H5','H6'),rule
                for a in (args[:4] if rule=='R8' else args):scoped(a)
                if rule=='R8':
                    a,b,c,u,w=args;order(u,a,w,guards)
                    expected=I(I(I(c,u),a),I(I(a,c),I(b,c)))
                elif rule=='H1':
                    v,a=args;expected=I(EX(v,Q(v,a)),a)
                elif rule=='H4':
                    a,b,c=args;expected=I(E(a,b),I(R(c,a),R(c,b)))
                elif rule=='H5':
                    v,a=args;expected=EX(v,E(a,v))
                else:
                    v,a,b=args;expected=I(Q(v,a),I(Q(v,I(a,b)),Q(v,b)))
                size=1
            assert expected==row['formula'],(name,j,rule)
            output.append(expected);weight.append(size)
        end=schema['endpoint'];assert type(end) is int and 0<=end<len(output)
        assert output[end]==schema['output'];scoped(schema['output'])
        done[name]=schema;sizes[name]=weight[end]
    assert cert['roots']==['reversedCadjRelatedMember','complementNegativeSpecialization']
    p=done[cert['roots'][0]];a,b,z,u=p['parameters']
    e=E(b,u);r=R(z,u);rhs=I(R(a,u),e)
    expected=I(Q(u,AND(I(rhs,r),I(r,rhs))),EX(u,AND(e,r)))
    assert not p['guards'] and p['output']==expected
    p=done[cert['roots'][1]];a,z,u,v=p['parameters']
    r=R(z,u);s=R(a,u);matrix=AND(I(r,N(s)),I(N(s),r))
    D=N(AND(R(z,v),R(a,v)))
    expected=I(Q(u,I(D,Q(u,D))),I(Q(u,matrix),D))
    assert not p['guards'] and p['output']==expected
    return {'templates':len(done),'primitive_and_call_counts':dict(counts),
            'root_expanded_sizes':{n:sizes[n] for n in cert['roots']}}

def main():
    raw=FILE.read_bytes();cert=json.loads(raw);result=check(cert)
    negative=[]
    for mode in ('unsupported_UI','assumed_SYM','wrong_point_endpoint','drop_vacuity','reverse_MP','self_call'):
        bad=copy.deepcopy(cert)
        if mode in ('unsupported_UI','assumed_SYM'):
            bad['templates'][-1]['proof'][0]['rule']='UI' if mode=='unsupported_UI' else 'SYM'
        elif mode=='wrong_point_endpoint':
            bad['templates'][-2]['output']=bad['templates'][-2]['parameters'][0]
        elif mode=='drop_vacuity':
            s=bad['templates'][-1];s['output']=bad['terms'][s['output']][2]
        elif mode=='reverse_MP':
            row=next(r for r in bad['templates'][-1]['proof'] if r['rule']=='MP');row['args'].reverse()
        else:
            row=next(r for r in bad['templates'][-1]['proof'] if r['rule']=='CALL');row['args'][0]=bad['templates'][-1]['name']
        try:check(bad)
        except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
        else:raise AssertionError(('invalid certificate accepted',mode))
    result.update(status='ROOT_INDEPENDENT_PARTIAL_NATIVE_REPLAY_PASS',certificate_sha256=hashlib.sha256(raw).hexdigest(),negative_controls=negative,
                  scope='Only the two explicit conditional native formulas. No native symmetry, ordinary-Q equivalence, literal runtime or new state count.',
                  checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/'q-native-partial-independent-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
