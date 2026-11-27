"use strict";
const assert = require("node:assert/strict");
const b = i => ["b", i];
const f = i => ["f", i];
const fun = (i, ...ts) => ["fn", i, ...ts];
const zero = fun(0), one = fun(1);
const atom = (r, x, y) => ["r", r, x, y];
const all = p => ["A", p];
function leafMap(t, visit) {
  if (t[0] !== "fn") return visit(t);
  return fun(t[1], ...t.slice(2).map(x => leafMap(x, visit)));
}
function mapTerms(p, onTerm, depth = 0) {
  const [tag, a, c] = p;
  if (tag === "r" || tag === "n") return [tag, a, onTerm(c, depth), onTerm(p[3], depth)];
  if (tag === "T" || tag === "F") return [tag];
  if (tag === "A" || tag === "E") return [tag, mapTerms(a, onTerm, depth + 1)];
  return [tag, mapTerms(a, onTerm, depth), mapTerms(c, onTerm, depth)];
}
function subst(p, vector, lift = true) {
  const [tag, a, c] = p;
  if (tag === "r" || tag === "n") {
    const sub = t => leafMap(t, z => z[0] === "f" ? z : vector[z[1]]);
    return [tag, a, sub(c), sub(p[3])];
  }
  if (tag === "T" || tag === "F") return [tag];
  if (tag === "A" || tag === "E") {
    const next = [b(0), ...vector.map(t => leafMap(t, z => lift && z[0] === "b" ? b(z[1] + 1) : z))];
    return [tag, subst(a, next, lift)];
  }
  return [tag, subst(a, vector, lift), subst(c, vector, lift)];
}
const dual = {r:"n", n:"r", T:"F", F:"T", A:"E", E:"A", and:"or", or:"and"};
function neg(p) {
  const [tag, a, c] = p;
  if (tag === "r" || tag === "n" || tag === "T" || tag === "F") return [dual[tag], ...p.slice(1)];
  if (tag === "A" || tag === "E") return [dual[tag], neg(a)];
  return [dual[tag], neg(a), neg(c)];
}
const imp = (a, c) => ["or", neg(a), c];
function indBody(k, lift = true) {
  const s = fun(0, b(0), one);
  return imp(subst(k, [zero], lift), imp(all(imp(k, subst(k, [s], lift))), all(k)));
}
function support(p) {
  let bound = 0, free = 0;
  mapTerms(p, (t, depth) => leafMap(t, z => {
    if (z[0] === "b") bound = Math.max(bound, z[1] + 1 - depth);
    else free = Math.max(free, z[1] + 1);
    return z;
  }));
  return {bound, free};
}
function close(p, correct = true) {
  return mapTerms(p, (t, depth) => leafMap(t, z =>
    z[0] === "f" ? b(z[1] + (correct ? depth : 0)) : z));
}
function B(x,y) { return x < y ? y * y + x : x * x + x + y; }
function tuple(...items) { return items.reduceRight((tail, head) => B(head,tail)); }
const num = BigInt;
function vector(ts) { return ts.reduceRight((v,x) => 1n + B(x,v),0n); }
function term(t) {
  if (t[0] === "b" || t[0] === "f") return 1n + B(t[0] === "b" ? 0n : 1n,num(t[1]));
  return 1n + tuple(2n,num(t.length - 2),num(t[1]),vector(t.slice(2).map(term)));
}
const tags = {r:0,n:1,T:2,F:3,and:4,or:5,A:6,E:7};
function formula(p) {
  const [tag,a,c] = p, n = num(tags[tag]);
  if (tag === "r" || tag === "n") return 1n + tuple(n,2n,num(a),vector([term(c),term(p[3])]));
  if (tag === "T" || tag === "F") return 1n + B(n,0n);
  if (tag === "A" || tag === "E") return 1n + B(n,formula(a));
  return 1n + tuple(n,formula(a),formula(c));
}
function fixture(k) {
  const K = formula(k), h = indBody(k), H = formula(h), m = support(h).free;
  const body = close(h), Body = formula(body);
  const freeVector = Array.from({length:m}, (_,i) => f(i));
  let p = body;
  for (let i = 0; i < m; i++) p = all(p);
  const P = formula(p);
  assert(support(k).bound <= 1);
  assert.equal(support(h).bound,0);
  assert.equal(support(body).free,0);
  assert.equal(support(body).bound,m);
  assert.equal(formula(subst(body,freeVector)),H);
  assert(K <= H && Body <= P && num(m) <= P);
  assert.deepEqual(neg(neg(h)),h);
  return {m, bits: P.toString(2).length};
}
const cases = [
  ["T"],
  atom(0,b(0),zero),
  atom(1,b(0),f(3)),
  all(atom(0,b(1),b(0))),
  all(atom(1,b(1),f(2))),
  ["or",all(atom(0,b(1),f(0))),atom(1,b(0),f(3))],
];
const records = cases.map(fixture);
const k = cases[4], h = indBody(k);
assert.notDeepEqual(close(h,false),close(h));
const bad = close(h,false), fv = Array.from({length:support(h).free},(_,i)=>f(i));
assert.notEqual(formula(subst(bad,fv)),formula(h));
assert.notEqual(formula(indBody(k,false)),formula(h));
console.log(JSON.stringify({node:process.version, inductionFixtures:records.length,
  parameterCounts:records.map(r=>r.m), largestCodeBits:Math.max(...records.map(r=>r.bits)),
  missingClosureDepth:"rejected", unliftedSuccessorSubstitution:"rejected"}));
