"""Replace N's universal reflexivity by E(0,0)=3, preserving Q211 files."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import hashlib
import json
import time
import guarded_n as g
import word_dp

HERE=Path(__file__).resolve().parent
q,a,p=g.q,g.a,g.p
axioms=[('reflexivity_seed','3') if name=='reflexivity' else (name,f) for name,f in g.axioms]
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([a.mac[t] for t in tokens])


def app(x,y):return 2*p.pair(x,y)+2
def eq(x,y):return 4*p.pair(x,y)+3
def imp(x,y):return 4*p.pair(x,y)


@lru_cache(None)
def collapse(t):
    if t==0 or t%2:return 0
    x,y=p.unpair((t-2)//2)
    assert x<t and y<t
    return app(collapse(x),collapse(y))


@lru_cache(None)
def tau(f):
    if f==0:return 0
    tag=f%4
    if tag==0:
        x,y=p.unpair(f//4)
        assert x<f and y<f
        return imp(tau(x),tau(y))
    if tag==3:
        x,y=p.unpair((f-3)//4)
        return eq(collapse(x),collapse(y))
    return f


def reflexivity_proof(t):
    """A literal finite proof for a code already in the closed subalgebra."""
    assert collapse(t)==t
    if t==0:return [('seed',eq(0,0))]
    x,y=p.unpair((t-2)//2)
    proof=reflexivity_proof(x)
    old=eq(x,x)
    new=eq(t,t)
    proof.append(('left_congruence',x,x,y,imp(old,new)))
    proof.append(('MP',len(proof)-2,len(proof)-1,new))
    return proof


def check_proof(proof):
    proved=[]
    for row in proof:
        tag=row[0]
        if tag=='seed':assert row[1]==3; result=row[1]
        elif tag=='left_congruence':
            _,x,y,z,result=row
            assert result==imp(eq(x,y),eq(app(x,z),app(y,z)))
        else:
            assert tag=='MP'
            _,i,j,result=row
            assert 0<=i<len(proved) and 0<=j<len(proved)
            assert proved[j]==imp(proved[i],result)
        proved.append(result)
    return proved[-1]


def composition(source):
    rows=json.loads(source.read_text())
    explicit=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    explicit=q.sp.apply_closed_splices(explicit,{(50,131):q.mac['2']})
    assert [r[1:] for r in rows]==[r[1:] for r in q.s.sites(explicit)]
    assert q.s.graph_intervals(rows)==q.s.graph_intervals(q.s.sites(explicit))
    assert q.s.graph_intervals(rows)==q.s.graph_arithmetic(rows)[0]
    D,H,c=p.add('old_d','x'),p.add('old_h','y'),'selector'
    rho=p.C(4,0,p.C(4,0,p.C(4,0,H,'old_d'),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    top,stack=rho,['old_top',2]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:stack.append(top);top=env[token]
        elif token.isdigit():stack.append(top);top=int(token)
        else:top=p.C(2 if token=='A' else 4,2 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    expected=[g.encode(f,env) for _,f in axioms]
    assert top==g.encode(g.guarded,env)
    assert stack==['old_top',2,rho]+expected[:-1]
    assert len(stack)-1==9 and expected[3]==3
    return {'uniform_rows':8,'heads_before_saved_top':9,'reflexivity_output':3,
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^10',
            'all_unaffected_word_and_CFG_edges_preserved':True}


def main():
    old=HERE/'guarded-n.sites.json'
    assert hashlib.sha256(old.read_bytes()).hexdigest()=='18a53543722209f388e729776f009ada7bf16b7022c613a479e84863eafdfd9d'
    proof_cases=total_steps=instance_cases=0
    for t in range(257):
        target=collapse(t)
        proof=reflexivity_proof(target)
        assert check_proof(proof)==eq(target,target)
        assert collapse(target)==target and target<=t
        proof_cases+=1
        total_steps+=len(proof)
    assert eq(0,0)==3 and collapse(app(0,0))==app(0,0)
    assert all(tau(n)==n for n in (0,1,2,3,15))
    for values in product(range(5),repeat=3):
        env=dict(zip(('a','b','c'),values))
        newenv={k:collapse(v) for k,v in env.items()}
        for name,f in g.axioms:
            assert tau(g.encode(f,env))==g.encode(f,newenv)
            instance_cases+=1
    word_dp.e.mac=a.mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    start=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'seed-reflexivity-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    assert g.word_checks()==19
    report={'status':'SEED_REFLEXIVITY_SOURCE_AND_PROOFS_PASS',
            'source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(old.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'contract':contract,
            'finite_reflexivity_proofs':proof_cases,'checked_proof_steps':total_steps,
            'numerical_schema_translation_cases':instance_cases,
            'symbolic_command_identities':19,'optimization_seconds':time.monotonic()-start,
            'scope':'Exact source and finite proof checks; closed-term translation conventional, no new binary table.'}
    (HERE/'seed-reflexivity-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
