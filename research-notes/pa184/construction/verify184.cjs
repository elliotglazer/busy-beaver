'use strict';

// Run with the pinned jamesyc/BusyBeaver checkout as the sole argument.
// The shared checker first reconstructs the 194-state intermediate.
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');
const { rows: hybrid, prior, sites, defs, audit, runBlank } = require('./verify.cjs');
const readHere = name => fs.readFileSync(path.join(__dirname, name), 'utf8');
const receipt = JSON.parse(readHere('receipt-184.json'));
const candidate = hybrid.map(row => row?.slice());

for (const [first, second, actions] of receipt.addedSparseRows) {
  for (const state of [first, second]) {
    for (const [bit, [write, direction, next]] of actions.entries()) {
      candidate[2 * state + bit] = [write, direction === 'R' ? 1 : -1, next];
    }
  }
}

const used = new Set();
const observed = new Proxy(candidate, {
  get(target, key, receiver) {
    if (typeof key === 'string' && /^\d+$/.test(key)) used.add(Number(key));
    return Reflect.get(target, key, receiver);
  }
});
const expected = runBlank(prior, 44181);
const boot = runBlank(observed, 44181);
assert.equal(boot.q, expected.q);
assert.equal(boot.x, expected.x);
assert.deepEqual(boot.t, expected.t);
const sparseAudit = audit(observed, sites, defs);
assert.equal(sparseAudit.errors, 0);
assert.equal(sparseAudit.cases, 6776);
assert.equal(sparseAudit.contracted, 3810);

// Both rows of every selector, arithmetic state, and padding-return state
// can be used outside the finite address window. The published arithmetic
// proof establishes the contract for these rows at every register size.
const protectedStates = [
  79, 59, 42, 26, 67, 69, 49, 52, 33, 89, 102,
  118, 106, 91, 74, 56, 70, 51, 36, 50, 66, 103,
  96, 111, 124, 125, 134, 117, 129
];
for (const q of protectedStates) {
  for (const bit of [0, 1]) {
    assert.deepEqual(candidate[2 * q + bit], prior[2 * q + bit]);
    used.add(2 * q + bit);
  }
}
assert.deepEqual([...used].sort((a, b) => a - b), receipt.liveSparseRows);

const classes = new Map(receipt.originalSparseClassEntries);
const omit = new Map([[196, 97], [113, 0], [199, 123], [114, 9]]);
const live = [...new Set([...used].map(i => i >> 1))].sort((a, b) => a - b);
const representatives = live.filter(q => !omit.has(q));
assert.equal(representatives.length, 184);
for (const old of live) {
  const expectedClass = representatives.indexOf(omit.get(old) ?? old);
  assert.equal(classes.get(old), expectedClass);
}
assert.equal(classes.size, live.length);
classes.set(192, 184);
const dense = Array(368);
for (const i of used) {
  const [write, direction, next] = candidate[i];
  const index = 2 * classes.get(i >> 1) + (i & 1);
  const expectedRow = [write, direction, classes.get(next)];
  assert.ok(Number.isInteger(expectedRow[2]));
  if (dense[index]) assert.deepEqual(dense[index], expectedRow);
  dense[index] = expectedRow;
}
for (let i = 0; i < dense.length; i++) dense[i] ??= [0, 1, 184];
const text = Array.from(dense, ([w, d, n], i) =>
  [i >> 1, i & 1, w, d === 1 ? 'R' : 'L', n].join(' ')
).join('\n') + '\n';
assert.equal(readHere('pa184.tm').replace(/\r\n/g, '\n'), text);
assert.equal(crypto.createHash('sha256').update(text).digest('hex'), receipt.tableSha256);

// Relabel each *literal* dense row by its representative and re-run the
// complete physical checks. This also exercises any unconstrained row
// whose default completion would affect one of the listed contracts.
const literal = [];
function originalLabel(denseLabel) {
  return denseLabel === 184 ? 192 : representatives[denseLabel];
}
for (const [i, [w, d, n]] of dense.entries()) {
  const q = originalLabel(i >> 1);
  literal[2 * q + (i & 1)] = [w, d, originalLabel(n)];
}
const check = audit(literal, sites, defs);
assert.equal(check.errors, 0);
assert.equal(check.contracted, 3810);
assert.equal(check.cases, 6776);
const literalBoot = runBlank(literal, 44181);
assert.equal(literalBoot.q, 157);
assert.equal(literalBoot.x, -121);
assert.deepEqual(literalBoot.t, expected.t);
console.log(JSON.stringify({
  working: 184, rows: 368, sha256: receipt.tableSha256,
  startupSteps: 44181, addressCases: check.cases, contractedEdges: check.contracted
}));
