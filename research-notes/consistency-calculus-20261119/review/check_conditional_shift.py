"""Adversarial finite checks of the paper command protocol.

AX heads are varied over zero/nonzero scaffold values with the proved residue
and implication-shape properties. This checks the macro algebra, not literal
formula emission or a binary table. Tuple stacks have an explicit zero tail.
"""
from pathlib import Path
import itertools
import json


def pair(a, b): return (a+b)*(a+b+1)//2+b
def imp(a, b): return 4*pair(a, b)
def all_code(a, b): return 4*pair(a, b)+2
def uncons(w): return (w[0], w[1:]) if w else (0, ())
S = ('s',)
A = ('a', 0, 0, 0)
N = [A]+[S]*7+[('m', 0)]
P = [A]+[S]*6+[('m', 1)]+N
O = N+[S]
D = N+N


class Model:
    def __init__(self, mask, gate, guard): self.mask, self.gate, self.guard = mask, gate, guard

    def heads(self, d, h):
        # Every zero choice is adversarial for the new conditional transfer.
        hs = [4*(i+1) if self.mask >> i & 1 else 0 for i in range(6)]
        rho = imp(4, imp(4, 0)) if self.mask >> 6 & 1 else imp(0, imp(0, 0))
        return (*hs, rho, all_code(d, h))

    def shift(self, s):
        t, w, d, h = s
        selected = h if h else t
        observe = {'sum': t+h == 1, 'weak': t == 0 and h == 1,
                   'cache': h == 1, 'selected': selected == 1}[self.guard]
        if observe: return None
        head, tail = uncons(w)
        return (h if h else t), tail, d, head

    def step(self, cmd, s):
        t, w, d, h = s
        if cmd[0] == 's': return self.shift(s)
        if cmd[0] == 'm':
            v = d+cmd[1]
            before = (v, (0,)+w, v, 0) if imp(t, v) == h else (0, w, v, 0)
            return self.shift(before)
        assert cmd[0] == 'a'
        before = self.gate, self.heads(d, h)+(t,)+w, 0, 0
        return self.shift(before)

    def run(self, cmds, s):
        for cmd in cmds:
            s = self.step(cmd, s)
            if s is None: return None
        return s


def main():
    count = dict(N=0, P=0, O=0, D=0, gates=0, heads=0, GEN=0, MP=0)
    stores = list(itertools.product((0,1,4), ((),(0,),(1,5)), (0,2), (0,1,4)))
    for mask, g, guard in itertools.product(range(128), (0, 4), ('sum','weak','cache','selected')):
        model = Model(mask, g, guard)
        for t, w, d, h in stores:
            s = t, w, d, h
            assert model.run(N, s) == (0, w, 0, t)
            assert model.run(P, s) == (0, (t,)+w, 0, 0)
            assert model.run(D, s) == (0, w, 0, 0)
            a, tail = uncons(w)
            assert model.run(O, s) == (None if t == 1 else (t, tail, 0, a))
            for name in ('N','P','O','D'): count[name] += 1
        for w in ((), (0,), (1,5)):
            assert model.run(D+[A]+O*8, (4,w,2,4)) == (g,w,0,0)
            count['gates'] += 1
            for j, f in enumerate(model.heads(2,4), 1):
                word = D if f == 0 else [A]+[S]*j+O*(8-j)
                assert model.run(word, (0,w,2,4)) == (f,w,0,0)
                count['heads'] += 1
            for a, i in itertools.product((0,1,4), (0,1,3)):
                setup = [S] if i == 0 else [('m',i)]
                assert model.run(P+setup+[A]+[S]*8, (a,w,0,0)) == (all_code(i,a),w,0,0)
                count['GEN'] += 1
            for a, b in itertools.product(range(5), repeat=2):
                # The two recursive Comp calls are represented by their exact
                # claimed normalized contracts, preserving the padded tail.
                s = model.run(D+P, (4,w,2,4))
                s = imp(a,b), s[1], 0, 0
                s = model.run(P,s)
                s = a, s[1], 0, 0
                result = model.run(P+[S,S,('m',b)]+O,s)
                assert result == (None if a == 1 or b == 1 else (b,w,0,0)), (mask,g,a,b,w,result)
                count['MP'] += 1
    result = {'status':'PASS_BOUNDED_COMMAND_MACRO_ALGEBRA', 'cases':count,
              'scaffold_families':256,
              'observation_variants':['sum=1','top=0 and cache=1','cache=1','selected top=1'],
              'scope':'Adversarial zero/nonzero heads satisfying residue/shape hypotheses; not actual AX emission, runtime, boot, or state count.'}
    out = Path(__file__).with_name('conditional-shift-macro-review.json')
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__': main()
