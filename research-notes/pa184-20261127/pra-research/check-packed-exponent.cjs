"use strict";
const assert = require("node:assert/strict");

function divisorPower(n) {
  if (n < 1) return false;
  for (let d = 2; d <= n; d++) if (n % d === 0 && d % 2 !== 0) return false;
  return true;
}
function hasWeight(weight, value) { return Math.floor(value / weight) % 2 === 1; }
function sourceMarker(m) {
  if (hasWeight(1, m) || !hasWeight(2, m)) return false;
  for (let i = 3; i <= m; i++) if (divisorPower(i)) {
    const root = Math.floor(Math.sqrt(i));
    if (hasWeight(i, m) !== (root * root === i && hasWeight(root, m))) return false;
  }
  return true;
}
function sourceDoublePower(i) {
  if (!divisorPower(i)) return false;
  for (let m = 0; m < 2 * i; m++) if (sourceMarker(m) && hasWeight(i, m)) return true;
  return false;
}
const powerLimit = 256;
for (let i = 0; i <= powerLimit; i++) {
  const expected = i === 2 || i === 4 || i === 16 || i === 256;
  assert.equal(sourceDoublePower(i), expected, "double-power marker at " + i);
}

function ext(u, value) { return (value / u) % u; }
function prefixWitness(x) {
  if (x < 1n) throw Error("positive exponent required");
  let X = 0n, Y = 0n, u = 4n, prefix = 0n;
  for (const digit of x.toString(2)) {
    prefix = 2n * prefix + BigInt(digit);
    X += u * prefix;
    Y += u * (1n << prefix);
    u *= u;
  }
  return [X, Y];
}
function packedAccept(x, y, X, Y, oddChanged = false) {
  if (x === 0n && y === 1n) return true;
  if (X > y ** 4n || Y > y ** 4n || ext(4n, X) !== 1n || ext(4n, Y) !== 2n) return false;
  let terminal = false;
  for (let u = 4n; u <= y * y; u *= u) {
    const a = ext(u, X), b = ext(u, Y);
    if (a === x && b === y) terminal = true;
    if (u <= y) {
      const nextA = ext(u * u, X), nextB = ext(u * u, Y);
      const even = nextA === 2n * a && nextB === b * b;
      const odd = nextA === 2n * a + 1n && nextB === (oddChanged ? 1n : 2n) * b * b;
      if (!(even || odd)) return false;
    }
  }
  return terminal;
}
for (let x = 1n; x <= 128n; x++) {
  const y = 1n << x;
  const [X, Y] = prefixWitness(x);
  assert(packedAccept(x, y, X, Y));
  assert(!packedAccept(x + 1n, y, X, Y));
}
const [X3, Y3] = prefixWitness(3n);
assert(!packedAccept(3n, 8n, X3, Y3, true));
assert(!packedAccept(3n, 8n, X3, Y3 - 1n * 16n));

// Enumerate all source-bounded X,Y in a small range, using the literal
// marker predicate rather than the double-power list in packedAccept.
function smallAcceptedOutputs(y) {
  const found = new Set();
  if (y === 1) found.add(0);
  const bases = [];
  for (let u = 3; u <= y * y; u++) if (sourceDoublePower(u)) bases.push(u);
  const read = (u, z) => Math.floor(z / u) % u;
  const limit = y ** 4;
  for (let X = 0; X <= limit; X++) if (read(4, X) === 1) {
    for (let Y = 0; Y <= limit; Y++) if (read(4, Y) === 2) {
      if (!bases.every(u => {
        if (u > y) return true;
        const a = read(u, X), b = read(u, Y);
        const A = read(u * u, X), B = read(u * u, Y);
        return (A === 2 * a && B === b * b) || (A === 2 * a + 1 && B === 2 * b * b);
      })) continue;
      for (const u of bases) if (read(u, Y) === y) found.add(read(u, X));
    }
  }
  return Array.from(found).sort((a, b) => a - b);
}
for (let y = 0; y <= 7; y++) {
  const expected = new Map([[1, [0]], [2, [1]], [4, [2]]]);
  assert.deepEqual(smallAcceptedOutputs(y), expected.get(y) || []);
}

// Check the x+1 cutoff in a strict-child recursion on a successor chain.
let mask = 0n;
for (let x = 0n; x < 32n; x++) {
  const bit = n => 1n << n;
  assert.equal(mask & bit(x), 0n);
  let next = 0n;
  for (let n = 0n; n <= x; n++) if (n === 0n || (mask & bit(n - 1n)) !== 0n) next |= bit(n);
  assert.notEqual(next & bit(x), 0n);
  mask = next;
}
console.log(JSON.stringify({node: process.version, literalMarkerInputs: 257,
  exhaustiveOutputsThrough: 7, witnessExponents: 128, cutoffCases: 32,
  wrongOddStep: "rejected", wrongPackedDigit: "rejected", earlyCutoff: "rejected"}));
