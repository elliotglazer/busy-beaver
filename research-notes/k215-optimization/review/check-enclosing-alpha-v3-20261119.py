"""Root check of whole C1/C3 source endpoints, independent of route-checker code."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,time
W=Path(__file__).resolve().parents[1]
START=time.monotonic()
base=W/'review/check-old-u-binding-20261119.py'
basepin=hashlib.sha256(base.read_bytes()).hexdigest()
assert basepin=='08117a963d155d780e9412337cfd8185a97f70a24d56193f0eadf9a89a2ea30e'
# Reuse root's already reviewed nearest-binder engine, stopping before its cases/writes.
prefix=[]
for s in ast.parse(base.read_text(encoding='utf-8')).body:
    if isinstance(s,ast.Assign) and any(isinstance(x,ast.Name) and x.id=='pairs' for x in s.targets):break
    prefix.append(s)
else:raise AssertionError('base source boundary')
e={'__file__':str(base)}
exec(compile(ast.Module(body=prefix,type_ignores=[]),str(base),'exec'),e)
g=e['g'];db=e['db'];t=g['t'];I,Q,AND,EX=g['I'],g['Q'],g['AND'],g['EX']
# Keep the full lexical stack for binding lookup, but memoize only bindings
# that can be observed by this subtree. Irrelevant ancestor spellings do not
# change an operand link. Their quantifier positions remain in stack.index.
relevant_cache={}
def relevant_db(j,stack=()):
    key=(j,tuple(sorted((v,stack.index(v)) for v in g['fv'](j) if v in stack)))
    if key in relevant_cache:return relevant_cache[key]
    e['contexts']+=1
    assert e['contexts']<e['CAP'], 'context cap'
    e['budget']()
    row=t[j]
    if row[0]=='NUM':
        assert row==('NUM',1)
        result=e['node'](('F',))
    elif row[0]=='R':
        result=e['node'](('R',e['operand'](e['label'](row[1]),stack),e['operand'](e['label'](row[2]),stack)))
    elif row[0]=='I':
        result=e['node'](('I',relevant_db(row[1],stack),relevant_db(row[2],stack)))
    else:
        assert row[0]=='Q'
        result=e['node'](('Q',relevant_db(row[2],(e['label'](row[1]),)+stack)))
    relevant_cache[key]=result
    return result
db=relevant_db
inputs={}
def load(path,pin):
    p=W/path;raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
    d=json.loads(raw);assert len(d['terms'])<50000
    inputs[path]=pin
    return d,g['reader'](d)
K='lanes/k-schema/viable-alternative/'
x,xi=load(K+'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
p,pi=load(K+'native-c1-partial-canonical-same-witness-linked-certificate.json','7469e9f8642fec4f0ffbef9eec5d306eb18c22f73e5b283ddab354ac1af3d4df')
c,ci=load(K+'native-c3-whole-witness-coordinate-certificate.json','cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44')
im,both,ex=g['im'],g['both'],g['ex']

def flatten(a,n):
    out=[]
    for _ in range(n-1):b,a=both(a);out.append(b)
    return out+[a]

def conjuncts(xs):
    a=xs[-1]
    for b in xs[-2::-1]:a=AND(b,a)
    return a

def strip(a,sequence):
    for v,count in sequence:
        binder,body=g['q'](a);assert binder==v
        d,a=im(body);assert d==Q(v+1,I(g['R'](1,v+1),g['R'](v,v+1)))
        for _ in range(count):_,a=im(a)
    return a

def existential_body(a,v):
    w,b=ex(a);assert w==v;return b

comparisons=[]
def check(name,a,b,expect,free):
    result=db(a)==db(b);assert result==expect,(name,result)
    assert sorted(g['fv'](a))==sorted(g['fv'](b))==free
    comparisons.append({'name':name,'binding_identical':result,'free_labels':free,'source_digest':e['canonical_hash'](db(a)),'target_digest':e['canonical_hash'](db(b))})

assert x['roots']['X0Composition_X17']==9457
matrix=strip(xi(9457),[(19,0),(20,4),(21,0),(22,4),(23,0),(24,3),(25,0),(26,3)])
fun,out=im(matrix);fun1,fun2=both(fun)
assert (fun,fun1,fun2,out)==(xi(8320),xi(8258),xi(8317),xi(9426))
assert p['output']==2670 and p['definitions']['PartiallyCanonicalSameWitness']==2119
pre,partial=im(pi(2670));assert partial==pi(2119) and pre==AND(xi(284),fun1)
check('C1_complete_same_witness_output',partial,out,True,[1,17,21,23,25])
check('C1_oldU_to_canonicalU',g['ar'](18676),xi(9325),True,[1,27])
assert db(pi(2670))!=db(xi(9457)), 'partial theorem is not full C1'

assert x['roots']['X0Inverse_X17']==14018
c3matrix=strip(xi(14018),[(19,0),(20,4),(21,0),(22,3)])
bij,c3out=im(c3matrix);assert bij==xi(13761) and c3out==xi(14002)
assert len(c['roots'])==1
ct=next(z for z in c['templates'] if z['name']==c['roots'][0]);assert ct['output']==43815
oldpre,oldout=im(ci(43815));ec_old,bij_old=both(oldpre)
assert oldpre==ci(33631) and ec_old==ci(30834) and bij_old==ci(33628)
check('C3_EC',xi(284),ec_old,True,[1,17])
check('C3_Bij_input',bij,bij_old,True,[1,17,19,21])
d23,inner=both(existential_body(oldout,23));typed,tail=both(existential_body(inner,24))
seven=flatten(typed,7);two=flatten(tail,2)
assert [d23]+seven[:4]+two==[ci(j) for j in [6544,6548,6563,7415,18676,40485,41381]]
assert seven[4:]==[ci(j) for j in [28953,30152,7464]]
projected=EX(23,AND(d23,EX(24,conjuncts(seven[:4]+two))))
check('C3_projected_complete_same_witness_output',projected,c3out,True,[1,17,19,21])
check('C3_original_output_still_needs_projection',oldout,c3out,False,[1,17,19,21])

assert x['roots']['EmptyClassImpliesX0_X17']==14031 and x['roots']['AllCurrentRelationsEmptyClassImpliesX0']==16525
openimp=xi(14031)
assert openimp==I(AND(xi(179),xi(284)),xi(14027))
assert xi(14027)==AND(xi(179),AND(xi(9457),AND(xi(13472),xi(14018))))
closedbody=strip(xi(16525),[(19,0),(20,3)])
assert closedbody==xi(16518)
check('X0_quantified_open_to_active_depth_body',Q(17,openimp),Q(19,closedbody),True,[1])
assert all(v not in g['fv'](xi(284)) for v in range(19,27))
assert set(range(19,25))<=g['labels'](xi(284))
assert e['contexts']<49000 and len(t)<50000 and time.monotonic()-START<24.5
report={'status':'ROOT_ENCLOSING_BINDING_AND_PROJECTION_SOURCE_PASS','utc':datetime.now(timezone.utc).isoformat(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'root_canonicalizer_sha256':basepin,'inputs':inputs,'reused_old_source_inputs':g['inputs'],'comparisons':comparisons,'C1_partial_conclusion_raw':2119,'C1_target_raw':9426,'C1_final_guard_raw':8320,'C3_dropped_conjuncts_raw':[28953,30152,7464],'X0_literal_grouping_checked':True,'EC_not_free_in_outer_binders':list(range(19,27)),'contexts':e['contexts'],'canonical_nodes':len(e['canon']),'elapsed_seconds':time.monotonic()-START,'scope':'Pinned whole-formula source checks and exact required projection structure only; no native theorem consumption or proof of C1/C3/X0.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
output=W/'review/enclosing-alpha-root-source-v3-20261119.json';output.open('xb').write(raw)
print(json.dumps({'status':report['status'],'sha256':hashlib.sha256(raw).hexdigest(),'comparisons':len(comparisons),'contexts':report['contexts'],'seconds':report['elapsed_seconds']}))
