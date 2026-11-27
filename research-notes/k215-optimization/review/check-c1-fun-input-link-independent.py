"""Independent exact-source and finite-parent review of the C1 Fun input link."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import ast, copy, hashlib, json, time
START=time.monotonic()
ROOT=Path(__file__).resolve().parent.parent
K=ROOT/'lanes/k-schema/viable-alternative'
E=ROOT/'lanes/equality-seed/full-q-n-calculus'
M=ROOT/'lanes/logical-basis/bb195-metatheory'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p,pin):
    raw=p.read_bytes()
    assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin
    return json.loads(raw)
pins={'range':'81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6',
      'total':'9118b4d8a643da3204074138ebf374fecf5905c54b903317f2e6a8d35e4a10ec',
      'adapter':'dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f'}
paths={'range':K/'native-c1-canonical-range-input-certificate.json',
       'total':K/'native-c1-canonical-total-input-certificate.json',
       'adapter':E/'native-c2-conjunction-adapter-certificate.json'}
parents={k:load(paths[k],v) for k,v in pins.items()}
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
LP='132bcefa0deaa7d922c0045a506fc2d9bc933f71ceea8234a57f736bb85184b3'
X=load(K/'x0-full-definition-block-v1.json',XP)
W=load(K/'native-c1-whole-witness-coordinate-certificate.json',WP)
L=load(K/'native-c1-canonical-fun-input-linked-certificate.json',LP)
terms=[]; pool={}
def mk(*key):
    if key not in pool:
        assert len(terms)<60000
        pool[key]=len(terms); terms.append(key)
    return pool[key]
def trans(ts,j,bindings=None):
    bindings=bindings or {}
    @lru_cache(None)
    def go(k):
        if k in bindings:return bindings[k]
        z=ts[k]
        if z[0]=='NUM':return mk(*z)
        assert z[0] in ('I','Q','R','E')
        return mk(z[0],go(z[1]),go(z[2]))
    return go(j)
F=mk('NUM',1)
def imp(j):
    z=terms[j];assert z[0]=='I'
    return z[1],z[2]
def conj(j):
    z,f=imp(j);assert f==F
    a,nb=imp(z);b,f=imp(nb);assert f==F
    return a,b
def allguard(j,n):
    z=terms[j];assert z[0]=='Q' and terms[z[1]]==('NUM',n)
    return imp(z[2])
def ex(j,n):
    z,f=imp(j);assert f==F
    z=terms[z];assert z[0]=='Q' and terms[z[1]]==('NUM',n)
    b,f=imp(z[2]);assert f==F
    return b
@lru_cache(None)
def fv(j):
    z=terms[j]
    if z[0]=='NUM':assert z==('NUM',1);return frozenset()
    if z[0] in ('R','E'):return frozenset(terms[k][1] for k in z[1:])
    if z[0]=='I':return fv(z[1])|fv(z[2])
    assert z[0]=='Q'
    return fv(z[2])-{terms[z[1]][1]}
# Recover the source Fun through its real current-domain and witness scopes.
body=trans(X['terms'],X['roots']['X0Composition_X17'])
for row,support,isclass in [(19,20,True),(21,22,True),(23,24,False),(25,26,False)]:
    dr,body=allguard(body,row);ds,body=allguard(body,support)
    assert fv(dr)=={1,row} and fv(ds)=={1,support}
    for k in range(4 if isclass else 3):
        field,body=imp(body)
        if k==0:assert fv(field)=={1,row,support}
premise,out=imp(body);cf,cg=conj(premise)
assert cf==trans(X['terms'],8258) and cg==trans(X['terms'],8317)
cr,ct=conj(cf)
assert (cr,ct)==(trans(X['terms'],8142),trans(X['terms'],8255))
root=next(t for t in W['templates'] if t['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
premise,oldout=imp(trans(W['terms'],root['output']))
ec,of=conj(premise);orr,ot=conj(of)
assert ec==trans(W['terms'],33242) and of==trans(W['terms'],34019)
assert (orr,ot)==(trans(W['terms'],33260),trans(W['terms'],34016))
_,inner=conj(ex(oldout,27));ex(inner,28)
assert fv(cf)==fv(of)=={1,17,19,23} and fv(ct)==fv(ot)=={1,17,23}
# Replay every actual finite parent under the unchanged strict native reader.
rp=M/'check-native-library-q218.py'
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert sha(rp)==RP
prefix=[]
for st in ast.parse(rp.read_text()).body:
    if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
    prefix.append(st)
env={'__file__':str(rp)}
exec(compile(ast.Module(body=prefix,type_ignores=[]),str(rp),'exec'),env)
replay=env['ns']['replay'];verified={}
for k,c in parents.items():
    verified[k],_,_,counts=replay(c)
    assert len(verified[k])==98 and not counts.get('CODE_ALIAS_R00',0)
exports={'range':'canonicalC1Range23X17Y19ToOldCompositionRange',
         'total':'canonicalC1Total23X17Y19ToOldCompositionTotal',
         'adapter':'nativeConjunctionMapForC2'}
expected_defs={'CanonicalC1Fun23X17Y19':cf,'OldCompositionFun23X17Y19':of,
               'CanonicalRange':cr,'OldRange':orr,'CanonicalTotal':ct,'OldTotal':ot}
def check(link):
    assert time.monotonic()-START<25
    assert link['parent_pins']==pins and link['exports']==exports
    assert link['full_x0_sha256']==XP and link['actual_witness_sha256']==WP
    ts=link['terms']
    convert=lambda j:trans(ts,j)
    assert {k:convert(v) for k,v in link['definitions'].items()}==expected_defs
    done=[]
    for i,row in enumerate(link['proof']):
        if row['rule']=='CALL':
            alias=row['parent'];name=row['export']
            assert name==exports[alias]
            schema=verified[alias][name];src=parents[alias]['terms']
            assert not schema['guards'] and len(row['args'])==len(schema['parameters'])
            bind=dict(zip(schema['parameters'],map(convert,row['args'])))
            for a,b in schema['disequalities']:
                u=terms[trans(src,a,bind)];v=terms[trans(src,b,bind)]
                assert u[0]==v[0]=='NUM' and u[1]!=v[1]
            conclusion=trans(src,schema['output'],bind)
        else:
            assert row['rule']=='MP'
            a,b=row['args'];assert 0<=a<i and 0<=b<i
            antecedent,conclusion=imp(done[a]);assert antecedent==done[b]
        assert conclusion==convert(row['formula'])
        done.append(conclusion)
    assert len(done)==5 and link['endpoint']==4
    assert done[4]==convert(link['output'])==mk('I',cf,of)
    return done
check(L)
negative=[]
def bad(name,edit):
    b=copy.deepcopy(L);edit(b)
    try:check(b)
    except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
    else:raise AssertionError(('accepted mutation',name))
bad('unverified parent',lambda b:b['parent_pins'].__setitem__('total','0'*64))
bad('invented export',lambda b:b['proof'][3].__setitem__('export','assumedTotal'))
bad('open premise',lambda b:b['proof'][3].__setitem__('rule','HYP'))
bad('self MP',lambda b:b['proof'][4]['args'].__setitem__(0,4))
bad('wrong child MP',lambda b:b['proof'][4]['args'].__setitem__(1,1))
bad('reversed Range actual',lambda b:b['proof'][0]['args'].__setitem__(0,b['definitions']['OldRange']))
bad('reversed Total actual',lambda b:b['proof'][0]['args'].__setitem__(2,b['definitions']['OldTotal']))
bad('erased source premise',lambda b:b.__setitem__('output',b['definitions']['OldCompositionFun23X17Y19']))
bad('wrong canonical definition',lambda b:b['definitions'].__setitem__('CanonicalC1Fun23X17Y19',b['definitions']['OldCompositionFun23X17Y19']))
bad('omitted final application',lambda b:b['proof'].pop())
bad('asserted full C1',lambda b:b.__setitem__('endpoint',0))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_FUN_INPUT_LINK_PASS',
'link_sha256':LP,'source_sha256':XP,'witness_sha256':WP,'parent_pins':pins,
'actual_parent_templates_replayed':{k:len(v) for k,v in verified.items()},
'checker_sha256':sha(Path(__file__)),'strict_reader_sha256':RP,
'endpoint':'canonical C1 Fun8258 implies actual old witness premise Fun34019',
'free_labels':[1,17,19,23],'total_free_labels':[1,17,23],
'rows':5,'negative_controls':negative,'seconds':time.monotonic()-START,
'scope':'Concrete linked finite native proof; no full C1/X0 or kernel claim.'}
assert report['seconds']<25
out=ROOT/'review/c1-fun-input-link-independent-check.json'
assert not out.exists()
out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report))