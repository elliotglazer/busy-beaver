import itertools, json, sys
from pathlib import Path
D=Path(__file__).resolve().parent
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType

def solve(source):
    rows=json.loads((D/source).read_bytes())
    choices={(r['q'],r['b']):[tuple(x) for x in r['choices']] for r in rows}
    must={(r['q'],r['b']) for r in rows if [] in r['sets']}
    labels=sorted({q for q,b in choices})
    labelset=set(labels)
    pairs=set(itertools.combinations(labels,2))
    def compatible(x,y):
        if x[:2]!=y[:2]: return False
        a,b=sorted([x[2],y[2]])
        return a==b or (192 not in (a,b) and (a not in labelset or b not in labelset or (a,b) in pairs))
    def possible(q,t):
        return all(any(compatible(x,y) for x in choices[q,b] for y in choices[t,b]) for b in [0,1] if (q,b) in must and (t,b) in must)
    while True:
        updated={p for p in pairs if possible(*p)}
        if pairs==updated: break
        pairs=updated
    pool=IDPool(); equiv={p:pool.id(p) for p in sorted(pairs)}
    select={(q,b,i):pool.id(('arm',q,b,i)) for (q,b),opts in choices.items() for i in range(len(opts))}
    clauses=[]
    active={(q,b):pool.id(('active',q,b)) for q,b in choices}
    keys={','.join(map(str,[q*2+b,*c])):select[q,b,i] for (q,b),opts in choices.items() for i,c in enumerate(opts) if i}
    for r in rows:
        for blockers in r['sets']:
            clauses.append([active[r['q'],r['b']]]+[keys[k] for k in blockers])
    for (q,b),opts in choices.items():
        vs=[select[q,b,i] for i in range(len(opts))]
        clauses.append(vs)
        for a,t in itertools.combinations(vs,2):clauses.append([-a,-t])
    for (q,t),v in equiv.items():
        for b in [0,1]:
            if (q,b) not in choices or (t,b) not in choices:continue
            for i,x in enumerate(choices[q,b]):
                for j,y in enumerate(choices[t,b]):
                    branch=[-v,-active[q,b],-active[t,b],-select[q,b,i],-select[t,b,j]]
                    if not compatible(x,y):clauses.append(branch)
                    elif x[2]!=y[2] and x[2] in labelset and y[2] in labelset:clauses.append(branch+[equiv[tuple(sorted([x[2],y[2]]))]])
    saved=[]
    for q in labels:
        adj=[x for x in labels if tuple(sorted([x,q])) in pairs]
        for a,b in itertools.combinations(adj,2):
            x=equiv[tuple(sorted([a,q]))];y=equiv[tuple(sorted([b,q]))];z=equiv.get((a,b));clauses.append([-x,-y]+([z] if z else []))
        pred=[equiv[a,q] for a in adj if a<q]
        if pred:
            s=pool.id(('saved',q));saved.append(s);clauses.append([-s]+pred)
    attempts=[]
    for n in range(183,185):
        bound=CardEnc.atleast(saved,bound=len(labels)-n,encoding=EncType.totalizer,vpool=pool)
        with Cadical195(bootstrap_with=clauses+bound.clauses) as solver:
            sat=solver.solve();attempts.append([n,sat])
            if sat:
                model=set(solver.get_model());options=[{'a':q*2+b,'w':c[i][0],'d':c[i][1],'n':c[i][2]} for (q,b),c in choices.items() for i in range(1,len(c)) if select[q,b,i] in model]
                return {'source':source,'roles':len(labels),'pairs':len(pairs),'attempts':attempts,'lower_bound':n,'options':options}
results=[solve('history-conditional.json')]
(D/'conditional-183.json').write_text(json.dumps(results,indent=2));print(results)


