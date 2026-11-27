"""Finite proof checker for the twelve-row descent calculus."""
from descent_price import descent_basis, k

BASIS = descent_basis()
CONSTANTS = {'K','S','false','imp','zero','succ','add','mul','eq','mu'}


def ground(t):
    if isinstance(t, str):
        return t in CONSTANTS
    return (isinstance(t, tuple) and len(t) == 3 and t[0] == '@'
            and ground(t[1]) and ground(t[2]))


def check(proof):
    done = []
    for command in proof:
        kind = command[0]
        if kind == 'axiom':
            _, name, env = command
            row = BASIS[name]
            variables = {x for x in ('a','b','c') if k.occurs(x, row)}
            if not isinstance(env, dict) or env.keys() != variables or not all(map(ground, env.values())):
                raise ValueError('invalid ground instance')
            t = k.instantiate(row, env)
        elif kind == 'mp':
            _, i, j = command
            if not (0 <= i < len(done) and 0 <= j < len(done)):
                raise ValueError('invalid references')
            head, args = k.unapps(done[j])
            if head != 'imp' or len(args) != 2 or done[i] != args[0]:
                raise ValueError('invalid detachment')
            t = args[1]
        elif kind == 'convert':
            _, i, t, path, reverse = command
            if not (0 <= i < len(done) and ground(t)):
                raise ValueError('invalid conversion statement')
            before, after = (t, done[i]) if reverse else (done[i], t)
            if k.one_step(before, path) != after:
                raise ValueError('invalid conversion step')
        else:
            raise ValueError('unknown command')
        k.TypeCheck().formula(t)
        done.append(t)
    if not done:
        raise ValueError('empty proof')
    return done[-1]


def first_redex(t, path=()):
    h, xs = k.unapps(t)
    if (h == 'K' and len(xs) >= 2) or (h == 'S' and len(xs) >= 3):
        return path
    if isinstance(t, str):
        return None
    left = first_redex(t[1], path+(0,))
    return left if left is not None else first_redex(t[2], path+(1,))


def reflexivity(x):
    left = k.add(x, 'zero')
    pred = k.abstract('z', k.eq('z', x))
    proof = [('axiom','add_zero',{'a':x}),
             ('axiom','eq_subst',{'a':left,'b':x,'c':pred})]
    formula = check(proof)
    while (path := first_redex(formula)) is not None:
        formula = k.one_step(formula, path)
        proof.append(('convert',len(proof)-1,formula,path,False))
    proof.append(('mp',0,len(proof)-1))
    proof.append(('mp',0,len(proof)-1))
    assert check(proof) == k.eq(x,x)
    return proof


if __name__ == '__main__':
    for x in ('zero', k.suc('zero'), k.mul('zero', 'zero')):
        print('Derived reflexivity:', len(reflexivity(x)), 'lines')
    for row in ('descent_previous','descent_universal'):
        env={'a':k.app('K','false')}
        if row=='descent_universal':
            env['b']='zero'
        check([('axiom',row,env)])
    print('Both descent schemas accept ground predicate instances.')
