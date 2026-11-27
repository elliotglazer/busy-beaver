"""Local logarithmic-interface UI schedules, x=0, with an arbitrary closed substitution term."""
from active_ui import Work
from closed_macro import START, closed_step, cost
from delta_codec import decode, encode
from general_ui import LocalUI, SYMBOL
from horn import q


class ClosedWork(Work):
    def __init__(self):
        super().__init__()
        self.flags = ()
        self.delta_peak = cost(START)
        self.max_facts = 0

    def issue(self, action):
        nxt = closed_step((self.state,self.flags),action)
        if nxt is None:
            raise ValueError(action)
        self.state,self.flags = nxt
        assert decode(encode(self.state)) == self.state
        self.path.append(action)
        self.slots = max(self.slots,len(self.flags))
        self.delta_peak = max(self.delta_peak,cost(nxt))
        self.max_facts = max(self.max_facts,len(self.state[1]))
        self.fresh += 1
        return self.fresh

    def closed_nt(self, x, t):
        name = self.issue(("nt_closed",self.objects.index(x),self.objects.index(t)))
        self.facts.append(name)
        return name


def parse(tree,kind):
    tokens = q.tokens(tree)
    arena = q.Arena(tokens)
    root = arena.parse(0,len(tokens),kind)
    sizes = []
    for n in arena.nodes:
        sizes.append(1+sum(sizes[c] for c in n.children))
    return arena.nodes,root,sizes


class ClosedUI(LocalUI):
    def __init__(self,formula,term):
        self.nodes,self.root,self.size = parse(term,"t")
        if any(n.tag == "v" for n in self.nodes):
            raise ValueError("open substitution term")
        self.w = ClosedWork()
        self.x,self.z,self.f = self.w.new("O"),self.w.new("Z"),self.w.new("F")
        self.packets = {}
        self.term = self.z
        self.term = self.plain(self.root)
        assert self.w.flags[self.w.objects.index(self.term)]
        self.nodes,self.root,self.size = parse(formula,"f")

    def clean(self,extras=()):
        super().clean((*extras,self.term))

    def local(self,i,children):
        n,w,x,z,f,t = self.nodes[i],self.w,self.x,self.z,self.f,self.term
        if n.tag == "z":
            nt = w.derive("nt-Z",(x,z),())
            return z,z,w.derive("st-vac",(x,t,z,z),(nt,))
        if n.tag == "f":
            nf = w.derive("nf-F",(x,f),())
            return f,f,w.derive("sf-vac",(x,t,f,f),(nf,))
        if n.tag == "v":
            label,ne = self.label(n.label,bool(n.label))
            v = w.new("V",label)
            if n.label == 0:
                return v,t,w.derive("st-hit",(x,t,v,t),())
            nt = w.derive("nt-V",(x,v),(ne,))
            return v,v,w.derive("st-vac",(x,t,v,v),(nt,))
        if n.tag == "q" and n.label == 0:
            body = self.plain(n.children[0])
            a = w.new("Q",x,body)
            nf = w.derive("nf-block",(x,a),())
            return a,a,w.derive("sf-vac",(x,t,a,a),(nf,))
        ss,ds,ps = (tuple(packet[j] for packet in children) for j in range(3))
        tag = SYMBOL[n.tag]
        if n.tag == "q":
            y,ne = self.label(n.label,True)
            nt = w.closed_nt(y,t)
            s = w.new(tag,y,*ss)
            d = s if ss == ds else w.new(tag,y,*ds)
            return s,d,w.derive("sf-Q",(x,t,s,d),(ne,nt,*ps))
        s = w.new(tag,*ss)
        d = s if ss == ds else w.new(tag,*ds)
        name = ("st-" if n.kind == "t" else "sf-")+tag
        return s,d,w.derive(name,(x,t,s,d),ps)


def target_of(formula,term):
    nodes,root,_ = parse(formula,"f")
    changed = []
    for n in nodes:
        ch = [changed[j] for j in n.children]
        if n.tag == "v":
            original = q.Var(n.label)
            result = term if n.label == 0 else original
        elif n.tag == "q":
            original = q.All(n.label,ch[0][0])
            result = original if n.label == 0 else q.All(n.label,ch[0][1])
        else:
            original = (n.tag,*(p[0] for p in ch))
            result = (n.tag,*(p[1] for p in ch))
        changed.append((original,result))
    a,d = changed[root]
    return q.Imp(q.All(0,a),d)
