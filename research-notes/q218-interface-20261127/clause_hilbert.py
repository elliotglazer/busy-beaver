"""Print original fixed-Horn propositional proofs for paid-gate clauses. No formula tree unfolding."""
from live_interface import RULES, Objects, check_proof
from theorem_bank import validate_dictionary
R = {name:i for i,(name,*_) in enumerate(RULES)}


class Hilbert:
    def __init__(self,d,rows=()):
        self.d,self.rows = d,list(rows)
        self.f = d.ids[("F",)]

    def I(self,a,b):
        return self.d.intern(("I",a,b))

    def N(self,a):
        return self.I(a,self.f)

    def emit(self,r,a,refs=()):
        self.rows.append((r,("Th",a),tuple(refs)))
        return len(self.rows)-1

    def at(self,r):
        return self.rows[r][1][1]

    def assume(self,a):
        return self.emit(-1,a)

    def mp(self,m,p):
        tag,a,b = self.d.nodes[self.at(m)]
        assert tag == "I" and a == self.at(p)
        return self.emit(R["MP"],b,(m,p))

    def lift(self,h,p):
        a = self.at(p)
        r = self.emit(R["K"],self.I(a,self.I(h,a)))
        return self.mp(r,p)

    def ident(self,a):
        i = self.I
        aa = i(a,a)
        k = self.emit(R["K"],i(a,i(aa,a)))
        l = self.emit(R["K"],i(a,aa))
        s = self.emit(R["S"],i(self.at(k),i(self.at(l),aa)))
        return self.mp(self.mp(s,k),l)

    def discharge(self,h):
        out,mapping = Hilbert(self.d),[]
        for r,(_,a),refs in self.rows:
            if r == -1 and a == h:
                p = out.ident(h)
            elif r == R["MP"]:
                m,n = (mapping[j] for j in refs)
                link = out.I(out.at(m),out.I(out.at(n),out.I(h,a)))
                p = out.mp(out.mp(out.emit(R["S"],link),m),n)
            else:
                if refs:
                    raise ValueError("a local theorem template must use propositional MP only")
                p = out.lift(h,out.emit(r,a))
            mapping.append(p)
        return out

    def splice(self,local,sources):
        mapping = []
        for r,(_,a),refs in local.rows:
            if r == -1:
                mapping.append(sources[a])
            else:
                mapping.append(self.emit(r,a,[mapping[j] for j in refs]))
        return mapping[-1]

    def dne(self,nn,a):
        # Open not-a and eliminate it via nn. The closing Peirce instance gives a.
        neg = self.N(a)
        tmp = Hilbert(self.d)
        h,y = tmp.assume(self.at(nn)),tmp.assume(neg)
        bot = tmp.mp(h,y)
        tmp.mp(tmp.emit(R["EF"],self.I(self.f,a)),bot)
        lemma = self.splice(tmp.discharge(neg),{self.at(nn):nn})
        return self.mp(self.emit(R["Peirce"],self.I(self.I(neg,a),a)),lemma)

    def unit(self,p):
        a = self.at(p)
        tmp = Hilbert(self.d)
        yes,no = tmp.assume(a),tmp.assume(self.N(a))
        tmp.mp(no,yes)
        return self.splice(tmp.discharge(self.N(a)),{a:p})

    def complement(self,lit):
        a = abs(lit)-1
        return self.N(a) if lit > 0 else a

    def code(self,clause):
        a = self.f
        for lit in reversed(clause):
            a = self.I(self.complement(lit),a)
        return a

    def consume(self,proof,clause,inputs):
        for lit in clause:
            proof = self.mp(proof,inputs[self.complement(lit)])
        assert self.at(proof) == self.f
        return proof


def close(tmp,lits):
    for h in reversed(lits):
        tmp = tmp.discharge(h)
    return tmp


def clause_step(out,cl,rule,refs,params,parent_clauses):
    if rule == "false":
        return out.ident(out.f)
    if rule == "seed":
        return out.unit(params[0])
    if rule == "gen":
        a = parent_clauses[0][0]-1
        x,j = params
        assert out.d.nodes[j] == ("Q",x,a)
        original = out.dne(refs[0],a)
        return out.unit(out.emit(R["GEN"],j,(original,)))
    tmp = Hilbert(out.d)
    outer = {out.at(r):r for r in refs}
    base = {a:tmp.assume(a) for a in outer}
    opposites = [tmp.complement(j) for j in cl]
    bases = dict(base)
    for h in opposites:
        bases[h] = tmp.assume(h)
    if rule == "definition":
        j,k = params
        _,a,b = out.d.nodes[j]
        if k == 0:
            tmp.mp(bases[tmp.N(b)],tmp.mp(bases[j],bases[a]))
        elif k == 1:
            mini = Hilbert(out.d)
            neg,x = mini.assume(tmp.N(a)),mini.assume(a)
            ex = mini.mp(neg,x)
            mini.mp(mini.emit(R["EF"],tmp.I(tmp.f,b)),ex)
            i = tmp.splice(mini.discharge(a),bases)
            tmp.mp(bases[tmp.N(j)],i)
        else:
            i = tmp.lift(a,bases[b])
            tmp.mp(bases[tmp.N(j)],i)
    elif rule == "resolution":
        pos,neg = parent_clauses
        pivot = params[0]-1
        mini = Hilbert(out.d)
        mbase = {a:mini.assume(a) for a in bases}
        mbase[tmp.N(pivot)] = mini.assume(tmp.N(pivot))
        mini.consume(mbase[tmp.code(pos)],pos,mbase)
        dn = tmp.splice(mini.discharge(tmp.N(pivot)),bases)
        bases[pivot] = tmp.dne(dn,pivot)
        tmp.consume(base[tmp.code(neg)],neg,bases)
    else:
        raise ValueError(rule)
    assert tmp.at(len(tmp.rows)-1) == tmp.f
    return out.splice(close(tmp,opposites),outer)


def extract(d,chart,rows,end):
    validate_dictionary(d)
    if chart.domain is not d:
        raise ValueError("dictionary mismatch")
    if type(end) is not int or not 0 <= end < len(rows):
        raise ValueError("no derivation")
    ground = Objects()
    for j,node in enumerate(d.nodes):
        assert ground.intern(node) == j
    out = Hilbert(ground,chart.rows)
    assert not chart.rows or check_proof(ground,out.rows,out.rows[-1][1])
    live = {end}
    for j in reversed(range(end+1)):
        if j in live:
            live.update(rows[j][2])
    proof_at = {}
    for j in sorted(live):
        cl,rule,refs,params = rows[j]
        proof_at[j] = clause_step(out,cl,rule,[proof_at[i] for i in refs],params,[rows[i][0] for i in refs])
        assert out.at(proof_at[j]) == out.code(cl)
    cl = rows[end][0]
    final = out.dne(proof_at[end],cl[0]-1) if len(cl) == 1 and cl[0] > 0 else proof_at[end]
    proof = out.rows[:final+1]
    assert check_proof(ground,proof,proof[-1][1])
    return ground,proof,len(live)
