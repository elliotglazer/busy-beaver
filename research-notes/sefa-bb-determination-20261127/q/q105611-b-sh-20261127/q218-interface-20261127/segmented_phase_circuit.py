"""Compile one candidate cycle into the segmented NAND grammar.

The circuit unrolls the literal table for the supplied LOCAL clock. Its loops
never range over candidate values. The clock and radius are hypotheses of the
production binding. An insufficient bound may yield a rejected diagram.
"""
from dataclasses import dataclass

from segmented_circuit_history import Circuit, Diagram, width


class Gates:
    def __init__(self, inputs, index_bits):
        self.inputs = inputs
        self.gates = [(0,), (1,)]
        self.zero, self.one = inputs, inputs + 1
        self.neg = {self.zero: self.one, self.one: self.zero}
        self.cached = {}
        # Simplify gates supported on at most these three FIXED index inputs.
        # This 8-bit identity table has constant cost for every candidate width.
        signatures = (240, 204, 170)
        self.sign = {i: signatures[i] for i in range(min(index_bits, 3))}
        self.sign[self.zero], self.sign[self.one] = 0, 255
        self.representative = {v: w for w, v in self.sign.items()}

    def nand(self, a, b):
        if self.zero in (a, b) or self.neg.get(a) == b:
            return self.one
        if a == self.one:
            a = b
        if b == self.one:
            b = a
        if a == b and a in self.neg:
            return self.neg[a]
        signature = None
        if a in self.sign and b in self.sign:
            signature = 255 ^ (self.sign[a] & self.sign[b])
            if signature in self.representative:
                return self.representative[signature]
        key = (min(a, b), max(a, b))
        if key not in self.cached:
            i = self.inputs + len(self.gates)
            self.gates.append((2, *key))
            self.cached[key] = i
            if signature is not None:
                self.sign[i] = signature
                self.representative[signature] = i
            if a == b:
                self.neg[a], self.neg[i] = i, a
        return self.cached[key]

    def inv(self, a):
        return self.nand(a, a)

    def both(self, a, b):
        return a if a == b else self.inv(self.nand(a, b))

    def either(self, a, b):
        return a if a == b else self.nand(self.inv(a), self.inv(b))

    def any(self, items):
        out = self.zero
        for v in items:
            out = self.either(out, v)
        return out

    def all(self, items):
        return self.inv(self.any(self.inv(x) for x in items))

    def mux(self, sel, yes, no):
        if yes == no:
            return yes
        if sel == self.one:
            return yes
        if sel == self.zero:
            return no
        return self.nand(self.nand(sel, yes), self.nand(self.inv(sel), no))

    def equal(self, a, b):
        return self.mux(a, b, self.inv(b))

    def literal(self, n):
        return self.one if n else self.zero

    def export(self, inputs, outputs):
        # Inputs occupy a prefix. Drop gates that do not feed these outputs.
        used = set(outputs)
        moved = {}
        keep = []
        for i in reversed(range(len(self.gates))):
            if self.inputs + i in used:
                used.update(self.gates[i][1:])
                keep.append(i)
        for i in used:
            if i < self.inputs:
                if i >= inputs:
                    raise ValueError('unexpected unexported input')
                moved[i] = i
        emitted = []
        for i in reversed(keep):
            g = self.gates[i]
            emitted.append((g[0], *(moved[x] for x in g[1:])))
            moved[self.inputs + i] = inputs + len(emitted) - 1
        return Circuit(inputs, tuple(emitted), tuple(moved[x] for x in outputs))


@dataclass(frozen=True)
class Layout:
    home: int
    immutable: tuple
    header_width: int
    last_address: int
    phase: int
    stacks: int
    slot: int

    def check(self, radius, bits, states):
        if not (self.stacks > 0 and 0 <= self.slot < self.stacks
                and self.header_width > 0 and 0 <= self.last_address < 1 << self.header_width
                and 0 < self.phase < states):
            raise ValueError('invalid raw phase layout')
        low = self.home - self.header_width - 2
        if min((low, *self.immutable)) < -radius or any(x >= low for x in self.immutable):
            raise ValueError('invalid immutable mask or radius')
        if self.home + 2 * (self.stacks + 1 + bits) - 1 > radius:
            raise ValueError('radius cannot hold canonical stack file')

    def tape(self, g, little, radius):
        active = [g.zero] * (len(little) + 1)
        for i in reversed(range(len(little))):
            active[i] = g.either(little[i], active[i+1])
        result = [g.zero] * (2 * radius + 1)
        for x in self.immutable:
            result[radius+x] = g.one
        for bit in range(self.header_width):
            if self.last_address >> bit & 1:
                result[radius+self.home-3-bit] = g.one
        at = radius + self.home
        for _ in range(self.slot+1):
            result[at+1] = g.one
            at += 2
        suffix_count = self.stacks - self.slot
        for i in range(len(little) + suffix_count):
            # After the last payload bit, print exactly suffix_count delimiters.
            here = active[i] if i < len(little) else g.zero
            prev = g.one if i < suffix_count else active[i-suffix_count]
            delimiter = g.both(prev, g.inv(here))
            result[at] = here
            result[at+1] = g.either(little[i] if i < len(little) else g.zero, delimiter)
            at += 2
        return result


def from_packed(packed):
    if not packed or len(packed) % 2:
        raise ValueError('invalid raw table')
    count = len(packed)//2
    if any(type(a) is not int or a < 0 or a//4 > count for a in packed):
        raise ValueError('invalid raw transition')
    return [[(a & 1, 1 if a & 2 else -1, a//4) for a in packed[i:i+2]]
            for i in range(0, len(packed), 2)]


def decrement(g, little):
    borrow = g.one
    result = []
    for x in little:
        result.append(g.mux(borrow, g.inv(x), x))
        borrow = g.both(borrow, g.inv(x))
    return result


def next_literal(g, table, control, head, tape):
    seen = g.any(g.both(h, b) for h, b in zip(head, tape))
    dest = [g.zero] * len(control)
    move_right, write = g.zero, g.zero
    for q, actions in enumerate(table):
        if control[q] == g.zero:
            continue
        for read, (w, d, v) in enumerate(actions):
            enabled = g.both(control[q], seen if read else g.inv(seen))
            dest[v] = g.either(dest[v], enabled)
            if d == 1:
                move_right = g.either(move_right, enabled)
            if w:
                write = g.either(write, enabled)
    # Only active steps through the first final configuration are certified.
    dest[-1] = g.either(dest[-1], control[-1])
    tape = [g.mux(h, write, b) for h, b in zip(head, tape)]
    left_src = [g.zero, *head[:-1]]
    right_src = [*head[1:], g.zero]
    head = [g.mux(move_right, a, b) for a, b in zip(left_src, right_src)]
    return dest, head, tape


def encode_hot(g, hot):
    return [g.any(v for i, v in enumerate(hot) if i >> bit & 1)
            for bit in reversed(range(width(len(hot)-1)))]


def select_number(g, incoming, bits):
    return g.all(v if incoming >> i & 1 else g.inv(v)
                 for i, v in enumerate(reversed(bits)))


def compile_diagram(packed, layout, blocks, local_bound, radius):
    if blocks < 2 or local_bound < 1 or radius < 1:
        raise ValueError('missing initialization or candidate phase')
    table = from_packed(packed)
    ju, su = width(blocks), width(local_bound)
    layout.check(radius, ju, len(table))
    g = Gates(ju+su, ju)
    j_bits = list(reversed(range(ju)))
    u_bits = list(range(ju, ju+su))
    init = g.inv(g.any(j_bits))
    final = select_number(g,blocks-1,list(range(ju)))
    # Candidate block j starts at Loaded(j-1); block zero starts virgin.
    tape = [g.both(g.inv(init), value)
            for value in layout.tape(g, decrement(g, j_bits), radius)]
    target = layout.tape(g, j_bits, radius)
    control = [g.zero]*(len(table)+1)
    control[0], control[layout.phase] = init, g.inv(init)
    head = [g.zero]*(2*radius+1)
    head[radius] = init
    loaded_head = radius+layout.home-2
    head[loaded_head] = g.either(head[loaded_head], g.inv(init))

    ell = [g.zero] * su
    ever = g.zero
    answer = [g.zero]*(width(len(table))+width(2*radius)+2*radius+1)
    for t in range(local_bound+1):
        if t:
            at_phase = g.both(control[layout.phase], head[loaded_head])
            if at_phase != g.zero:
                at_phase = g.both(at_phase, g.all(g.equal(a,b) for a,b in zip(tape,target)))
            hit = g.mux(final,control[-1],at_phase)
            first = g.both(hit, g.inv(ever))
            ever = g.either(ever, hit)
            for i in range(su):
                if t >> (su-i-1) & 1:
                    ell[i] = g.either(ell[i], first)
        selected = select_number(g,t,u_bits)
        row = [*encode_hot(g,control), *encode_hot(g,head), *tape]
        answer = [g.either(old,g.both(selected,v)) for old,v in zip(answer,row)]
        if t < local_bound:
            control,head,tape = next_literal(g,table,control,head,tape)
    return Diagram(blocks,local_bound,radius,g.export(ju,ell),g.export(ju+su,answer))
