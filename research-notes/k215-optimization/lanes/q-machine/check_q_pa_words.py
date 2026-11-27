"""Symbolic command-word identities for the m=11 PA-driver Q stack.

The abstract code algebra uses only the exact tag, zero and injection facts
needed by the words. Unknown arithmetic comparisons fail closed. This is a
source calculation, not a new kernel certificate.
"""
from dataclasses import dataclass
from pathlib import Path
import json


@dataclass(frozen=True)
class Code:
    kind: str
    args: tuple


def var(name, positive=False):
    return Code('positive' if positive else 'variable', (name,))


def add(a, b):
    if a == 0: return b
    if b == 0: return a
    if isinstance(a, int) and isinstance(b, int): return a+b
    return Code('sum', (a,b))


def I(a, b):
    return 0 if a == b == 0 else Code('I', (a,b))


def classes(a):
    # 2 means any integer >=2, never the exact value2.
    if isinstance(a, int): return {min(a,2)}
    if a.kind == 'positive': return {2}
    if a.kind in ('U', 'head'): return {2}
    if a.kind in ('gate', 'rho', 'I'): return {0,2}
    return {0,1,2}


def residues(a):
    if isinstance(a, int): return {a % 4}
    if a.kind in ('I', 'rho', 'gate'): return {0}
    if a.kind == 'U': return {2}
    return {0,1,2,3}


def nonzero(a):
    if 0 not in classes(a): return True
    if isinstance(a, Code) and a.kind == 'I':
        return nonzero(a.args[0]) or nonzero(a.args[1])
    return False


def eq(a, b):
    if a == b: return True
    if isinstance(a,int) and isinstance(b,int): return False
    if not residues(a) & residues(b): return False
    if (a == 0 and nonzero(b)) or (b == 0 and nonzero(a)): return False
    raise AssertionError(('Undecided arithmetic equality', a, b))


def halts(t, h):
    outcomes = {a+b == 1 for a in classes(t) for b in classes(h)}
    assert len(outcomes) == 1, ('Undecided halt guard',t,h)
    return outcomes.pop()


def cons(a, w): return Code('cons', (a,w))


def uncons(w):
    if w == 0: return 0,0
    assert w.kind == 'cons', ('Unknown stack pop',w)
    return w.args


def heads(D,H,c,d,h):
    return [Code('head',(j,D,H,c)) for j in range(9,0,-1)] + [Code('rho',(D,c,H,d)),Code('U',(d,h))]


def gate(c,D,H):
    if c == D or c == H: return 0
    if all(isinstance(v,int) for v in (c,D,H)): return 548
    return Code('gate',(c,D,H))


def AX(c,x,y): return ('ax',c,x,y)
def MP(x): return ('mp',x)
SHIFT = ('shift',)
M = 11


def step(command, state):
    t,w,d,h = state
    if command[0] == 'ax':
        _,c,x,y = command
        D,H = add(d,x),add(h,y)
        stack = cons(t,w)
        for a in reversed(heads(D,H,c,d,h)):
            stack = cons(a,stack)
        return gate(c,D,H),stack,0,0
    if command[0] == 'shift':
        if halts(t,h): return None
        a,tail = uncons(w)
        return h,tail,d,a
    y = add(d,command[1])
    if eq(I(t,y),h): return y,cons(0,w),y,0
    return 0,w,y,0


def run(word,state):
    for command in word:
        state = step(command,state)
        if state is None: return None
    return state


POP = [AX(0,0,0)] + [SHIFT]*(M+2)
PUSH = [AX(0,0,0)] + [SHIFT]*M + [MP(0)]
DISCARD = [MP(1),AX(1,0,0)] + [SHIFT]*(M+1) + [MP(0)]


def pops(n): return POP*n


def main():
    t,w,d,h,a,D,H,c,b = [var(n) for n in ('t','w','d','h','a','D','H','c','b')]
    assert run(POP,(t,cons(a,w),d,h)) == (t,w,0,a)
    assert run(PUSH,(t,w,d,h)) == (0,cons(t,w),0,0)
    assert run(DISCARD,(t,w,0,0)) == (0,w,0,0)
    checks = 3
    for j in range(1,10):
        word = DISCARD + [AX(c,D,H)] + [SHIFT]*(j+1) + pops(M-j)
        assert run(word,(t,w,0,0)) == (heads(D,H,c,0,0)[j-1],w,0,0)
        checks += 1
    assert run(DISCARD+[AX(1,0,0)]+pops(M+1),(t,w,0,0)) == (548,w,0,0)
    checks += 1
    for u in (0,var('u',positive=True)):
        x = var('x')
        word = DISCARD + ([] if u == 0 else [MP(u)]) + [AX(b,x,c)] + [SHIFT]*M + POP
        assert run(word,(t,w,0,0)) == (Code('rho',(add(u,x),b,c,u)),w,0,0)
        checks += 1
    for antecedent in (0,1,var('a>=2',positive=True)):
        word = [SHIFT,SHIFT,MP(b),AX(b,0,0)] + [SHIFT]*(M+2)
        result = run(word,(0,cons(antecedent,cons(I(antecedent,b),w)),0,0))
        assert result == (None if antecedent == 1 else (b,w,0,0))
        checks += 1

    # Display the lag explicitly. Use simple names so the receipt is readable.
    labels = [f'Q{j}' for j in range(9,0,-1)] + ['rho8','U','old_top']
    top,cache = 'bridge_or_zero','zero_cache'
    displayed = [{'shifts':0,'top':top,'cache':cache}]
    for n,label in enumerate(labels+['old_stack_head'],1):
        top,cache = cache,label
        displayed.append({'shifts':n,'top':top,'cache':cache})
    assert displayed[11]['top'] == 'rho8'
    assert displayed[12]['top'] == 'U'
    assert displayed[13]['top'] == 'old_top'
    report = {'status':'PASS_SYMBOLIC_COMMAND_IDENTITIES','uniform_identities':checks,
              'heads_excluding_gate_and_saved_top':M,'pop_shifts':M+2,
              'push_shifts':M,'discard_shifts':M+1,
              'shift_trace':displayed,
              'scope':'Symbolic identities using exact PA command effects and fail-closed tag arithmetic. '
                      'The new AX head-tag and prefix bindings are separate source obligations; no kernel certificate.'}
    Path(__file__).with_name('q-pa-command-words.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__': main()
