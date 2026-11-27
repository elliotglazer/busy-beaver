"""Prove every guard in the stored reverse certificate by code-term bounds.
Uses exact Cantor-code constructors, not sampled valuations.
For n=x+y, tri(n)>=n for all natural n. Thus pair(x,y)>=x,y.
For I=4*pair strictness holds when either input is provably positive.
For positive tags R/Q/E strictness is unconditional; succ is strict.
"""
import json,hashlib,sys
from pathlib import Path
BASE=Path(__file__).parent
prefix=sys.argv[1] if len(sys.argv)>1 else 'reverse'
assert prefix in ('reverse','combined')
raw=(BASE/(prefix+'-certificate.json')).read_bytes(); cert=json.loads(raw)
terms=[]
for row in cert['terms']:
    if row[0] in ('zero','parameter'):terms.append(tuple(row))
    else:terms.append((row[0],*[terms[x] for x in row[1:]]))


def positive(t):
    tag=t[0]
    if tag in ('R','Q','E','succ'):return True
    if tag=='I':return any(positive(x) for x in t[1:])
    return False


def bound_path(outer,inner):
    if outer==inner:return []
    if outer[0] not in ('I','R','Q','E','succ'):return None
    strict=outer[0]!='I' or any(positive(x) for x in outer[1:])
    for slot,child in enumerate(outer[1:],1):
        tail=bound_path(child,inner)
        if tail is not None:
            return [{'constructor':outer[0],'slot':slot,'strict':strict}]+tail
    return None


def neq(a,b,assumptions):
    if (a,b) in assumptions or (b,a) in assumptions:
        return {'rule':'case_hypothesis'}
    path=bound_path(a,b)
    if path is not None and any(e['strict'] for e in path):return {'rule':'left_strictly_greater','path':path}
    path=bound_path(b,a)
    if path is not None and any(e['strict'] for e in path):return {'rule':'right_strictly_greater','path':path}
    raise AssertionError('Guard not proved: '+repr((a,b)))


a,b,d=map(lambda n:('parameter',n),('a','b','d'))
allproofs={}
for name,root in cert['outputs'].items():
    assumptions={(a,b)}
    if name in ('reverse_first_generic','reverse_second_generic'):assumptions.add((d,b))
    needed=set()
    def visit(k):
        if k in needed:return
        needed.add(k)
        for p in cert['nodes'][k][2]:visit(p)
    visit(root)
    proofs=[]
    for k in sorted(needed):
        rule,_,_,argids=cert['nodes'][k];args=[terms[i] for i in argids]
        if rule in ('EqVac','RelVac'):
            x,y,i=args
            proofs.append({'node':k,'kind':rule,'conditions':[neq(i,x,assumptions),neq(i,y,assumptions)]})
        elif rule=='Seed':
            binder,m=args
            proofs.append({'node':k,'kind':rule,'conditions':[neq(m,binder,assumptions)]})
        elif rule in ('KSeed','SafeSeed'):
            input_,output,m=args
            proofs.append({'node':k,'kind':rule,'conditions':[neq(m,input_,assumptions),neq(m,output,assumptions)]})
        elif rule=='MatrixVac':raise AssertionError('Unexpanded matrix-vacuity interface')
    allproofs[name]={'case_assumptions':[list(p) for p in sorted(assumptions,key=repr)],'guarded_nodes':len(proofs),'proofs':proofs}
# Required negative control: identical terms cannot satisfy a strict guard.
try:neq(a,a,set())
except AssertionError:negative=True
else:raise AssertionError('False guard accepted')
rec={'status':'ALL_REVERSE_CERTIFICATE_GUARDS_PROVED_STRUCTURALLY','certificate_sha256':hashlib.sha256(raw).hexdigest(),'basis':'Exact native Cantor coding; tri(n)>=n; I=4pair strict for positive input, R/Q/E=4pair+positive tag strict, successor strict. Constructor-bound paths are transitive. No finite sampling substitutes for these inequalities.','false_guard_rejected':negative,'outputs':allproofs,'remaining_scope':'These arithmetic bound rules have a written elementary justification, not a separate Lean/Rocq certificate. Propositional K/S/DNE remain imported derived interfaces of the unchanged dominated-rho8 basis.'}
(BASE/(prefix+'-guards.json')).write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'status':rec['status'],'false_guard_rejected':negative,'guarded_nodes':{k:v['guarded_nodes'] for k,v in allproofs.items()},'certificate_sha256':rec['certificate_sha256']}))

