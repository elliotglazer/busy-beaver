"""Retain matching native operations at both ends of the axiom splice."""
from types import FunctionType
from functools import lru_cache
from zschema import build
from ports import pieces, mapped, bind
from intake import ops

@lru_cache(None)
def at_cut(left, right):
    lo = mapped(bind[164 + left][1])
    hi = mapped(bind[304 - right][2])
    roots = pieces(lo, hi)
    # The pinned compiler takes these three region constants as module globals.
    # Give this splice a private namespace; control logic and checks are identical.
    namespace = dict(build.__globals__, lo=lo, hi=hi, prefixes=roots)
    return FunctionType(build.__code__, namespace, build.__name__, build.__defaults__), roots

def emit(word, layout, mode):
    base, sep, spec = mode.partition('-cut')
    if not sep:
        return build(word, layout)
    left, right = map(int, spec.split('x'))
    old = ops[164:]
    end = len(word) - right
    assert 0 <= left < len(old)-right <= len(old) and left < end
    assert word[:left] == old[:left] and word[end:] == old[len(old)-right:]
    assert not left or old[left-1] != 'push'
    assert old[len(old)-right-1] != 'push'
    fn, roots = at_cut(left, right)
    if layout == 'balanced' and len(roots) != 7:
        raise ValueError('balanced donor layout has seven roots')
    return fn(word[left:end], layout)
