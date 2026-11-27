"""Independent replay of supplementary, author-supplied H11 certificates.

No author's checker or generator is imported. Only this review's separately
written nine-rule checker is imported to bind the ordinary source endpoints.
"""
from pathlib import Path
from collections import Counter
import gzip, hashlib, json
from check_independent import Invalid, require, integer, replay as equation_replay

HERE = Path(__file__).resolve().parent
SUPPLEMENT = HERE / 'inputs' / 'pra243-review'

def freeze(v):
    return tuple(map(freeze, v)) if type(v) is list else v

class Graph:
    def __init__(self):
        self.nodes = []
        self.index = {}
        self.sort = []
    def make(self, tag, *args):
        key = (tag,) + args
        if key not in self.index:
            if tag in ('Z', 'S', 'L', 'R'):
                require(not args, 'constant arguments'); sort = 0
            elif tag == 'parameter':
                require(len(args) == 1 and type(args[0]) is str, 'parameter'); sort = 0
            else:
                require(tag in ('C', 'P', 'It', 'E', 'Imp') and len(args) == 2, 'constructor')
                want = int(tag == 'Imp')
                require(all(integer(i) and i < len(self.nodes) and self.sort[i] == want for i in args), 'constructor sort')
                sort = int(tag in ('E', 'Imp'))
            self.index[key] = len(self.nodes)
            self.nodes.append(key); self.sort.append(sort)
        return self.index[key]
    def C(self, a, b): return self.make('C', a, b)
    def P(self, a, b): return self.make('P', a, b)
    def J(self, a, b): return self.make('It', a, b)
    def E(self, a, b): return self.make('E', a, b)
    def Imp(self, a, b): return self.make('Imp', a, b)
    def constants(self):
        self.z, self.s, self.l, self.r = [self.make(t) for t in ('Z', 'S', 'L', 'R')]
        self.i = self.P(self.l, self.r)
        self.b = self.P(self.z, self.i)
        self.t = self.P(self.C(self.s, self.l), self.r)
    def D(self, f): return self.P(self.l, self.P(f, self.r))
    def rule(self, k, a, b, c):
        C, P, J, E, Im = self.C, self.P, self.J, self.E, self.Imp
        require(integer(k) and 1 <= k <= 11, 'only eleven axioms')
        require(all(integer(v) and v < len(self.nodes) and self.sort[v] == 0 for v in (a,b,c)), 'axiom parameter sort')
        forms = {
          1: lambda: E(C(C(a,b),c),C(a,C(b,c))),
          2: lambda: E(C(self.z,a),self.z),
          3: lambda: E(C(self.l,P(a,b)),a),
          4: lambda: E(C(self.r,P(a,b)),b),
          5: lambda: E(C(J(a,b),self.b),a),
          6: lambda: E(C(J(a,b),self.t),C(b,J(a,b))),
          7: lambda: Im(E(c,a),Im(E(c,b),E(a,b))),
          8: lambda: Im(E(a,b),E(C(a,c),C(b,c))),
          9: lambda: Im(E(a,b),E(C(c,a),C(c,b))),
          10: lambda: Im(E(C(self.l,a),C(self.l,b)),Im(E(C(self.r,a),C(self.r,b)),E(a,b))),
          11: lambda: Im(E(C(a,self.b),b),Im(E(C(a,self.t),C(c,a)),E(a,J(b,c))))
        }
        return forms[k]()
    def pack(self, xs):
        if len(xs) == 0: return self.z
        if len(xs) == 1: return xs[0]
        return self.P(xs[0], self.pack(xs[1:]))
    def projection(self, k, j):
        require(0 <= j < k, 'projection')
        if k == 1: return self.i
        if j == 0: return self.l
        if k == 2: return self.r
        return self.C(self.projection(k-1,j-1),self.r)
    def recursion(self, g, h):
        v = self.J(self.P(self.z,self.P(g,self.i)),self.P(self.C(self.s,self.l),self.P(h,self.C(self.r,self.r))))
        return v, self.C(self.C(self.l,self.r),v)
    def function(self, f):
        tag = f[0]
        if tag == 'zero': return self.z
        if tag == 'succ': return self.s
        if tag == 'proj': return self.projection(f[1],f[2])
        if tag == 'comp':
            v = self.C(self.function(f[2]),self.pack([self.function(g) for g in f[3]]))
            return v if f[1] else self.C(v,self.z)
        require(tag == 'rec', 'source function')
        from check_independent import function as arity
        g,h = self.function(f[1]),self.function(f[2])
        if arity(f) >= 2: return self.recursion(g,h)[1]
        adapted_h = self.C(h,self.P(self.l,self.C(self.l,self.r)))
        return self.C(self.recursion(g,adapted_h)[1],self.P(self.i,self.z))
    def term(self, k, t):
        if t[0] == 'var': return self.projection(k,t[1])
        f = self.function(t[1])
        return self.C(f,self.pack([self.term(k,u) for u in t[2]])) if t[2] else f

def supplied_goals(g, kind):
    E,C,P = g.E,g.C,g.P
    if kind == 'recursion-calibration':
        base,step = g.make('parameter','g'),g.make('parameter','h')
        v,f = g.recursion(base,step)
        return [], {
          'index_preserved':E(C(g.l,v),g.l),
          'parameter_preserved':E(C(C(g.r,g.r),v),g.r),
          'state_reconstruction':E(v,g.D(f)),
          'ordinary_recursion_base':E(C(f,g.b),base),
          'ordinary_recursion_step':E(C(f,g.t),C(step,g.D(f)))}
    if kind == 'goodstein-calibration':
        f,h,w = [g.make('parameter',s) for s in ('F','G','W')]
        return [E(C(f,g.b),C(h,g.b)), E(C(f,g.t),C(w,g.D(f))), E(C(w,g.D(h)),C(h,g.t))], {'ordinary_goodstein_conclusion':E(f,h)}
    historical = json.loads((SUPPLEMENT/'historical'/('pra12-'+kind+'.json')).read_bytes())
    source = freeze(historical['definitions']['source_rows'])
    ends,_ = equation_replay(source)
    require(len(source) == (10 if kind == 'goodstein-adapter' else 12), 'source length')
    require(tuple(row[0] for row in source[-2:]) == ('GOODSTEIN','SUBST'), 'actual Goodstein use')
    k,a,b = ends[-1]
    require(k == 1 and b == ('var',0) and a[0] == 'app' and a[1][0] == 'rec', 'fixture conclusion')
    from check_independent import ZERO
    require(a[2] == ((('var',0),) if kind == 'goodstein-adapter' else (('var',0),ZERO)), 'fixture arguments')
    goals = {f'source_line_{j}':E(g.term(k,a),g.term(k,b)) for j,(k,a,b) in enumerate(ends)}
    q = [g.projection(4,j) for j in range(4)]
    f,h = g.make('parameter','F_context'),g.make('parameter','G_context')
    goals.update({
      'context4_base':E(g.pack([g.z]+[g.projection(3,j) for j in range(3)]),g.b),
      'context4_step':E(g.pack([C(g.s,q[0])]+q[1:]),g.t),
      'context4_update_F':E(g.pack([q[0],f]+q[1:]),g.D(f)),
      'context4_update_G':E(g.pack([q[0],h]+q[1:]),g.D(h))})
    return [],goals

def replay(kind, obj):
    require(obj['schemas'] == 11, 'schema declaration')
    g = Graph()
    for j, raw in enumerate(obj['nodes']):
        require(g.make(*raw) == j, 'DAG numbering')
    g.constants()
    premises, expected = supplied_goals(g,kind)
    require(obj['premises'] == premises, 'exact open premises')
    require(set(obj['expected']) == set(expected), 'exact target names')
    proof = []
    counts = Counter()
    for j, row in enumerate(obj['proof']):
        tag,*args = row; counts[tag] += 1
        if tag == 'AX':
            require(len(args) == 4, 'AX record'); result = g.rule(*args)
        elif tag == 'PREM':
            require(len(args) == 1 and integer(args[0]) and args[0] < len(premises), 'PREM record')
            result = premises[args[0]]
        else:
            require(tag == 'MP' and len(args) == 2 and all(integer(i) and i < j for i in args), 'MP record')
            form = g.nodes[proof[args[0]]]
            require(len(form) == 3 and form[0] == 'Imp' and form[1] == proof[args[1]], 'MP antecedent')
            result = form[2]
        proof.append(result)
    for name,target in expected.items():
        index, annotated = obj['expected'][name]
        require(integer(index) and index < len(proof), 'target proof index')
        require(annotated == target == proof[index], 'target formula binding')
    return {'proof_rows':len(proof),'rules':dict(counts),'premises':len(premises),'exact_targets':len(expected)}

def main():
    result = {}
    for kind in ('recursion-calibration','goodstein-calibration','goodstein-adapter','goodstein-parameter'):
        packed = (SUPPLEMENT/(kind+'-h11.json.gz')).read_bytes()
        raw = gzip.decompress(packed); obj = json.loads(raw)
        record = replay(kind,obj)
        record.update({'compressed_sha256':hashlib.sha256(packed).hexdigest(),'unpacked_sha256':hashlib.sha256(raw).hexdigest()})
        first_ax = next(i for i,row in enumerate(obj['proof']) if row[0] == 'AX')
        changed = dict(obj); changed['proof'] = list(obj['proof'])
        changed['proof'][first_ax] = ['AX',12,0,0,0]
        try:
            replay(kind,changed)
        except Invalid:
            record['extra_axiom_rejected'] = True
        else:
            raise Invalid('extra axiom accepted')
        result[kind] = record
    result['independent_horn_checker_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['role'] = 'Supplementary finite certificates; the pinned paper does not require these additional files.'
    (HERE/'horn-receipt.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps(result,indent=2))

if __name__ == '__main__': main()
