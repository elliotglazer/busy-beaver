"""Construct the local UI proof for every ordinary formula, with x=0 and substitution term zero."""
from active_ui import Work
from delta_codec import decode, encode
from horn import q

SYMBOL = {"z":"Z", "v":"V", "s":"S", "+":"A", "*":"M", "f":"F", "e":"E", "i":"I", "q":"Q"}


class WireWork(Work):
    def __init__(self):
        super().__init__()
        self.delta_peak = 2
        self.max_facts = 0

    def issue(self, action):
        handle = super().issue(action)
        wire = encode(self.state)
        assert decode(wire) == self.state
        self.delta_peak = max(self.delta_peak, len(wire))
        self.max_facts = max(self.max_facts, len(self.facts) + (action[0] == "derive"))
        return handle


class LocalUI:
    def __init__(self, formula):
        tokens = q.tokens(formula)
        arena = q.Arena(tokens)
        self.root = arena.parse(0,len(tokens),"f")
        self.nodes = arena.nodes
        self.size = []
        for n in self.nodes:
            self.size.append(1 + sum(self.size[j] for j in n.children))
        self.w = WireWork()
        self.x, self.z, self.f = self.w.new("O"), self.w.new("Z"), self.w.new("F")
        self.packets = {}

    def order(self, root, block):
        stack = [(root, False)]
        while stack:
            i, finished = stack.pop()
            n = self.nodes[i]
            if finished or not n.children or (block and n.tag == "q" and n.label == 0):
                yield i
            else:
                stack.append((i, True))
                for c in sorted(n.children,key=lambda j:self.size[j]):
                    stack.append((c, False))

    def clean(self, extras=()):
        keep, facts = {self.x,self.z,self.f,*extras}, set()
        for s,d,p in self.packets.values():
            keep.update((s,d))
            facts.add(p)
        self.w.trim(keep, facts)

    def label(self, j, need_ne=False):
        if j == 0:
            assert not need_ne
            return self.x, None
        tags = []
        while j:
            tags.append("L" if j % 2 else "R")
            j = (j - 1) // 2
        root = self.x
        for i, tag in enumerate(reversed(tags)):
            old = root
            root = self.w.new(tag,old)
            if i + 1 < len(tags) and old != self.x:
                self.w.drop(old)
        ne = self.w.derive("neq-O"+tags[0],(self.x,root),()) if need_ne else None
        return root, ne

    def plain(self, i):
        built = {}
        for j in self.order(i, False):
            n = self.nodes[j]
            ch = [built.pop(c) for c in n.children]
            if n.tag == "z":
                handle = self.z
            elif n.tag == "f":
                handle = self.f
            elif n.tag in ("q","v"):
                label,_ = self.label(n.label)
                handle = self.w.new(SYMBOL[n.tag], label, *ch)
            else:
                handle = self.w.new(SYMBOL[n.tag], *ch)
            built[j] = handle
            self.clean(built.values())
        return built[i]

    def local(self, i, children):
        n, w, x, z, f = self.nodes[i], self.w, self.x, self.z, self.f
        if n.tag == "z":
            a = w.derive("nt-Z",(x,z),())
            return z,z,w.derive("st-vac",(x,z,z,z),(a,))
        if n.tag == "f":
            a = w.derive("nf-F",(x,f),())
            return f,f,w.derive("sf-vac",(x,z,f,f),(a,))
        if n.tag == "v":
            label,ne = self.label(n.label, bool(n.label))
            v = w.new("V",label)
            if n.label == 0:
                return v,z,w.derive("st-hit",(x,z,v,z),())
            a = w.derive("nt-V",(x,v),(ne,))
            return v,v,w.derive("st-vac",(x,z,v,v),(a,))
        if n.tag == "q" and n.label == 0:
            body = self.plain(n.children[0])
            a = w.new("Q",x,body)
            independent = w.derive("nf-block",(x,a),())
            return a,a,w.derive("sf-vac",(x,z,a,a),(independent,))
        ss, ds, ps = (tuple(p[j] for p in children) for j in range(3))
        tag = SYMBOL[n.tag]
        if n.tag == "q":
            y,ne = self.label(n.label,True)
            nt = w.derive("nt-Z",(y,z),())
            s = w.new("Q",y,*ss)
            d = s if ss == ds else w.new("Q",y,*ds)
            return s,d,w.derive("sf-Q",(x,z,s,d),(ne,nt,*ps))
        s = w.new(tag,*ss)
        d = s if ss == ds else w.new(tag,*ds)
        name = ("st-" if n.kind == "t" else "sf-") + tag
        return s,d,w.derive(name,(x,z,s,d),ps)

    def build(self):
        for i in self.order(self.root, True):
            n = self.nodes[i]
            blocked = n.tag == "q" and n.label == 0
            children = [] if blocked else [self.packets.pop(j) for j in n.children]
            self.packets[i] = self.local(i, children)
            self.clean()
        s,d,proof = self.packets[self.root]
        bound = self.w.new("Q",self.x,s)
        head = self.w.new("I",bound,d)
        self.w.derive("UI",(head,),(proof,))
        return self.w


def target(formula):
    # Independent literal zero substitution on supplied syntax, respecting blocking binders.
    tokens = q.tokens(formula)
    arena = q.Arena(tokens)
    root = arena.parse(0,len(tokens),"f")
    original, replaced = [], []
    for n in arena.nodes:
        ch = [original[j] for j in n.children]
        ds = [replaced[j] for j in n.children]
        if n.tag == "v":
            s = q.Var(n.label)
            d = q.Z if n.label == 0 else s
        elif n.tag == "q":
            s = q.All(n.label,ch[0])
            d = s if n.label == 0 else q.All(n.label,ds[0])
        else:
            s, d = (n.tag,*ch), (n.tag,*ds)
        original.append(s)
        replaced.append(d)
    return q.Imp(q.All(0,original[root]),replaced[root])
