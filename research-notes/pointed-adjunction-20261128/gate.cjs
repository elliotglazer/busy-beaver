'use strict';
const assert = require('node:assert/strict');

function compileGate(defs) {
  const branch = (l, r) => ({l, r});
  const inc = {op: ['inc', 1]};
  const macros = {
    a: defs.node58, b: defs.node55, c: defs.node70, I: defs.node65,
    F: branch(defs.node49, inc), R: branch(defs.node65, inc),
    Q: branch(defs.node65, branch(inc, inc)),
  };
  const imp = (x,y) => ['I',x,y];
  const mem = (x,y) => ['R',x,y];
  const all = (x,y) => ['Q',x,y];
  const neg = x => imp(x,'F');
  const A = mem('a','b'), Z = mem('c','b');
  const point = imp('c', Z);
  const gate = upper => all('c',imp(all('b',neg(imp(imp(A,point),neg(imp(Z,upper))))),neg(point)));
  const oldGate = gate('c'), newGate = gate(imp(neg(A),'c'));
  function postfix(expr) {
    if (typeof expr === 'string') return [expr];
    const [op,a,b] = expr;
    return [...postfix(op === 'Q' ? b : a), ...postfix(op === 'Q' ? a : b), op];
  }
  function balanced(xs) {
    if (xs.length === 1) return xs[0];
    const k = Math.floor(xs.length/2);
    return branch(balanced(xs.slice(0,k)), balanced(xs.slice(k)));
  }
  function ops(n) { return n.op ? [n.op] : [...ops(n.l),...ops(n.r)]; }
  function footprint(n) {
    if (n.op) {
      const [op,k] = n.op;
      return [op==='dec' ? 1 : op==='breakTo' ? k : 0, op==='continueTo' ? k : 0, op==='halt'];
    }
    const a=footprint(n.l), b=footprint(n.r);
    return [Math.max(0,a[0]-1,b[0]),Math.max(0,a[1],b[1]-1),a[2]||b[2]];
  }
  const original = ops(defs.trie);
  const lo=2746, hi=3557;
  const materialize = f => balanced(postfix(f).map(k=>macros[k]));
  assert.deepEqual(original.slice(lo,hi),ops(materialize(oldGate)));
  const replacement = materialize(newGate);
  assert.deepEqual(footprint(replacement),[0,0,false]);
  function splice(n, at) {
    const end=at+ops(n).length;
    if (end<=lo || at>=hi) return n;
    if (lo<=at && end<=hi) {
      assert.deepEqual(footprint(n),[0,0,false]);
      return at===lo ? replacement : null;
    }
    const left=splice(n.l,at), right=splice(n.r,at+ops(n.l).length);
    if (!left || !right) {
      const kept=left||right;
      if (kept) assert.deepEqual(footprint(kept).slice(0,2),[0,0]);
      return kept;
    }
    return branch(left,right);
  }
  const tree=splice(defs.trie,0);
  assert.deepEqual(ops(tree),[...original.slice(0,lo),...ops(replacement),...original.slice(hi)]);
  return tree;
}
module.exports = {compileGate};
