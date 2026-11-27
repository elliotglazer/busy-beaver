'use strict';

// Run with the same upstream checkout as verify184.cjs. All damage is in memory.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
require('../verify184.cjs');
const { audit, runBlank, sites, defs } = require('../verify.cjs');
const local = name => fs.readFileSync(path.join(__dirname, '..', name), 'utf8');
const receipt = JSON.parse(local('receipt-184.json'));
const source = local('pa184.tm').replace(/\r\n/g, '\n');

function parseTable(raw) {
  const lines = raw.split('\n');
  assert.equal(lines.pop(), '');
  assert.equal(lines.length, 368);
  return lines.map((line, index) => {
    const match = /^(\d+) ([01]) ([01]) ([LR]) (\d+)$/.exec(line);
    assert.ok(match);
    const [, q, b, write, direction, next] = match;
    assert.equal(2 * Number(q) + Number(b), index);
    assert.ok(Number(next) <= 184);
    return [Number(write), direction === 'R' ? 1 : -1, Number(next)];
  });
}

const table = parseTable(source);
const queue = [0], seen = new Set(queue);
for (const q of queue) {
  for (const bit of [0, 1]) {
    const next = table[2*q+bit][2];
    if (next < 184 && !seen.has(next)) {
      seen.add(next);
      queue.push(next);
    }
  }
}
assert.equal(seen.size, 184);
const haltRows = table.flatMap(([w, d, n], i) =>
  n === 184 ? [[i >> 1, i & 1, w, d, n]] : []);
assert.deepEqual(haltRows, [[157, 0, 0, -1, 184]]);
const keys = sites.map(([p]) => p.replace(/0+$/, ''));
assert.equal(new Set(keys).size, 2966);
assert.equal(Math.max(...sites.map(([p]) => p.length)), 37);
assert.equal(sites[22][0], '100000');
const boot = runBlank(table, 44181);
assert.equal(boot.q, 149);
assert.equal(boot.x, -121);
const ones = new Set(boot.t);
const bit = p => Number(ones.has(boot.x + p));
const addr = '100000'.padEnd(39, '0');
for (let i = 0; i < 39; i++) assert.equal(bit(-i), 1-Number(addr[i]));
assert.equal(Array.from({length:8}, (_, i) => bit(i+1)).join(''), '01111110');
let p = -39;
while (bit(p)) p--;
assert.equal(p, -86);
assert.equal(bit(p--), 0);
assert.equal(bit(p--), 0);
const registers = [];
while (registers.length < 9) {
  let count = 0;
  while (bit(p)) { count++; p--; }
  assert.ok(count > 0);
  registers.push(count-1);
  p--;
}
assert.deepEqual(registers, [2,0,0,0,0,0,0,0,0]);
assert.ok(boot.t.every(x => x > boot.x + p));

// The physical auditor uses sparse protocol labels. Undo only the relabeling.
const representatives = [];
for (const [old, q] of receipt.originalSparseClassEntries) {
  representatives[q] = Math.min(representatives[q] ?? Infinity, old);
}
representatives[184] = 192;
function lift(dense) {
  const sparse = [];
  for (let i = 0; i < dense.length; i++) {
    const [w, d, n] = dense[i];
    sparse[2*representatives[i>>1]+(i&1)] = [w, d, representatives[n]];
  }
  return sparse;
}
const positive = audit(lift(table), sites, defs);
assert.equal(positive.errors, 0);
assert.equal(positive.cases, 6776);
assert.equal(positive.contracted, 3810);

const shortText = source.split('\n').slice(0,-2).join('\n')+'\n';
assert.throws(() => parseTable(shortText));
const badHalt = table.slice();
badHalt[314] = [0, -1, 149];
const lostHalt = audit(lift(badHalt), sites, defs);
assert.ok(lostHalt.errors > 0);
const badSites = structuredClone(sites);
const changedSite = badSites.findIndex(([, op]) => op[0] === 'inc');
assert.ok(changedSite >= 0);
badSites[changedSite][1][1] = String((Number(badSites[changedSite][1][1])+1)%9);
const badOperand = audit(lift(table), badSites, defs);
assert.ok(badOperand.errors > 0);
const alteredEdges = { ...defs, node166: ['node165', 'continueTo2'] };
assert.deepEqual(defs.node166, ['node165', 'continueTo3']);
const wrongEdge = audit(lift(table), sites, alteredEdges);
assert.ok(wrongEdge.first.some(row => row[1] === 'target'));
assert.equal(wrongEdge.contracted, 3806);
const badStart = table.slice();
badStart[0] = [1,-1,184];
const stopped = runBlank(badStart,44181);
assert.equal(stopped.k,1);
assert.equal(stopped.q,184);
console.log(JSON.stringify({
  node: process.version, states: seen.size, rows: table.length, uniqueHaltRow: haltRows[0],
  distinctAddresses: keys.length, maxAddressBits: 37, bootGate: 86, registers,
  positive, negative: {
    missingRowRejected: true, deletedHaltErrors: lostHalt.errors,
    alteredOperandErrors: badOperand.errors, changedSite, earlyHaltStep: stopped.k,
    alteredSourceEdges: wrongEdge.errors, firstEdgeDifference: wrongEdge.first[0]
  }
}));
