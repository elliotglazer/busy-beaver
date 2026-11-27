"""Replay uniform witnesses after a two-parameter structural substitution.

This creates no new proof rules and writes only a small receipt. It does not
import the producer. The predicate is P(n,(a,b)) = N((n-a)+(b-n)).
"""
from pathlib import Path
import copy,gzip,hashlib,json,sys
from verify_sum_fragments import verify

HERE=Path(__file__).parent

def substitute(cert,parameter_name='witness_predicate_body'):
    nodes=[];ids={};mapping={}
    def put(op,*args):
        key=(op,*args)
        if key not in ids:ids[key]=len(nodes);nodes.append(list(key))
        return ids[key]
    def replacement():
        l,r,add,sub=[put(x) for x in ('L','R','ADD','SUB')]
        c=lambda a,b:put('C',a,b);p=lambda a,b:put('P',a,b)
        minus=lambda a,b:c(sub,p(a,b))
        return c(add,p(minus(l,c(l,r)),minus(c(r,r),l)))
    for i,old in enumerate(cert['nodes']):
        op,*args=old
        if op=='parameter' and args==[parameter_name]:value=replacement()
        else:value=put(op,*([mapping[x] for x in args] if op in ('C','P','SUM','E','Imp') else args))
        mapping[i]=value
    out=copy.deepcopy(cert);out['nodes']=nodes
    for row in out['proof']:
        if row[0]=='AX':row[2:]=[mapping[i] for i in row[2:]]
    for goal in out['conclusions'].values():goal['formula']=mapping[goal['formula']]
    return out

def main():
    results=[]
    names=sys.argv[1:] or ['invariant','selection','count-prefix','failure-value','decomposition','positive','predecessor-bound','downstep-true','downstep-false','downstep-full']
    for name in names:
        assert name in ('invariant','selection','count-prefix','failure-value','decomposition','positive','predecessor-bound','downstep-true','downstep-false','downstep-full','quantifier-witness-forall','quantifier-witness-exists')
        quantifier=name.startswith('quantifier-witness-')
        path=HERE/(('sum-' if name.startswith('downstep-') or quantifier else 'sum-witness-')+name+'.json.gz')
        original=json.loads(gzip.decompress(path.read_bytes()))
        concrete=substitute(original,'bounded_predicate_body' if quantifier else 'witness_predicate_body')
        mode={'quantifier_witness':name.rsplit('-',1)[1]} if quantifier else {'witness':name}
        result=verify(concrete,witness_instance=True,**mode)
        bad=copy.deepcopy(concrete)
        bad['conclusions'][next(iter(bad['conclusions']))]['formula']=0
        try:verify(bad,witness_instance=True,**mode)
        except (AssertionError,KeyError):pass
        else:raise AssertionError('incorrect specialized endpoint accepted')
        result.update(source=path.name,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
            specialized_predicate='N((n monus a)+(b monus n)); parameter tuple (a,b)',
            proof_rules_added=0,negative_controls=1)
        results.append(result)
    receipt={'status':'PASS_STRUCTURAL_SUBSTITUTION_AND_INDEPENDENT_REPLAY',
        'results':results,'certificate_copies_written':0,'full_EFA_reverse_proof':False}
    suffix='-bounds' if names==['decomposition','positive','predecessor-bound'] else '-downstep' if names==['downstep-true','downstep-false','downstep-full'] else ''
    if names==['quantifier-witness-forall','quantifier-witness-exists']:suffix='-quantifier'
    (HERE/('sum-witness-substitution'+suffix+'-replay.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))

if __name__=='__main__':main()
