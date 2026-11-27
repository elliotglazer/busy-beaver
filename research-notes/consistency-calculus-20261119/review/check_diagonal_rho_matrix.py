"""Bounded matrix test of diagonal rho8 plus a truth constant and modus ponens.

This is only a test of a proposed propositional basis. It does not encode
the other ZF axiom heads and cannot refute the whole changed set calculus.
"""
from itertools import product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def check(size):
    tested = valid = 0
    first = None
    # Designated value 0; I(0,0)=0; MP requires I(0,a)!=0 for a!=0.
    for first_row in product(range(1, size), repeat=size-1):
        for rest in product(range(size), repeat=size*(size-1)):
            table = (0,) + first_row + rest
            tested += 1

            def imp(a, b):
                return table[size*a+b]

            def rho(a, d, h, v):
                return imp(imp(imp(h, v), d), imp(imp(d, h), imp(a, h)))

            if any(rho(a,d,h,d) != 0 for a,d,h in product(range(size), repeat=3)):
                continue
            valid += 1
            bad = next(((a,d,h,v) for a,d,h,v in product(range(size), repeat=4)
                        if rho(a,d,h,v) != 0), None)
            if bad is not None and first is None:
                first = {'size': size, 'table': [list(table[i*size:(i+1)*size])
                                                 for i in range(size)],
                         'bad_full_rho_assignment_a_d_h_v': bad,
                         'bad_value': rho(*bad)}
    return {'size': size, 'matrices_tested': tested,
            'diagonal_valid': valid, 'countermodel': first}


if __name__ == '__main__':
    result = {'scope': 'diagonal rho8, designated truth constant and MP only',
              'sizes': [check(2),check(3)]}
    (ROOT/'diagonal-rho-matrices.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))
