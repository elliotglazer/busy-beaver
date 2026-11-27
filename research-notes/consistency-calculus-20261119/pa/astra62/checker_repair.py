"""Preserve the published prototype and restrict its axiom substitutions."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sk_pa_calculus as old


def check(proof):
    commands = list(proof)
    for command in commands:
        if command[0] == 'axiom':
            _, name, substitution = command
            row = old.BASIS[name]
            variables = {v for v in ('a', 'b', 'c') if old.occurs(v, row)}
            if not isinstance(substitution, dict) or substitution.keys() != variables:
                raise ValueError('substitution must assign exactly the row metavariables')
    return old.check(commands)


if __name__ == '__main__':
    attack = [('axiom', 'eq_refl', {'eq': 'K', 'a': 'false'}),
              ('convert', 0, 'false', [], False)]
    assert old.check(attack) == 'false'
    try:
        check(attack)
    except ValueError:
        pass
    else:
        raise AssertionError('fixed-symbol rewrite accepted')
    assert check([('axiom', 'eq_refl', {'a': 'zero'})]) == old.eq('zero', 'zero')
    print('Original derives false. Repair rejects fixed-symbol substitution and accepts reflexivity.')
