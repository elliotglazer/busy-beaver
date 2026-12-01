// node replay.mjs /path/to/upstream-git-clone
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const cwd = process.argv[2];
assert.ok(cwd, 'Pass the path to the upstream Git checkout.');
const pin = '13e4190f8a56988f248bc95ecd2fc4a3958e7996';
const git = (...args) => execFileSync('git', args, { cwd, maxBuffer: 8e6 });
const blob = path => git('show', pin + ':ZF187/' + path);
const sha = data => createHash('sha256').update(data).digest('hex');
const table = blob('data/zf187.tm');
assert.deepEqual(readFileSync(new URL('zf187.tm', import.meta.url)), table);
assert.equal(sha(table), '14e8b5ab169303a068d9706fc48ce70372385c2d2953b279f5f7750d43558262');
const source = blob('data/source.json');
const challenge = blob('ProofSources/ZF187/Challenge.lean').toString();
const normalized = challenge.replace(/(def literalRows[^\n]*\n)[\s\S]*?\n\]/, 'TABLE')
  .replaceAll('187', '192').replace(/\s+/g, ' ').trim();
// Compute the same digest on Chang's 88c1fdbb ZF192/ProofSources/ZF192/Challenge.lean.
assert.equal(sha(normalized), '6c1b4e3ca2a900bd25b822a026565c70bae8e4d305d557c2c4906b02348294ff');
assert.equal(sha(source), 'f0d8a65c6fd773d04fe290e0798914ca768d91f4ef75222387a6191f1a7fa769');
for (const [path, expected] of Object.entries({
  Support: '99828ea200f8e6bc78359c5c5b7d838bb7737257',
  Vendor: 'c2730600e8f9408fa70b0886a83fda201cdb47c4',
})) assert.equal(git('rev-parse', pin + ':ZF187/' + path).toString().trim(), expected);

const delta = Array.from({length: 187}, () => []);
let haltArms = 0;
for (const line of table.toString().trim().split('\n')) {
  const match = /^(\d+) ([01]) ([01]) ([LR]) (\d+)$/.exec(line);
  assert.ok(match);
  const [, q, read, write, move, next] = match;
  assert.ok(+q < 187 && +next <= 187 && !delta[q][read]);
  delta[q][read] = {write: +write, dir: move === 'R' ? 1 : -1, next: +next};
  if (+next === 187) haltArms++;
}
assert.ok(delta.every(row => row[0] && row[1]));
assert.equal(haltArms, 1);
assert.deepEqual(delta[0], [
  {write: 1, dir: 1, next: 93},
  {write: 1, dir: -1, next: 151},
]);
assert.deepEqual(delta[161][0], {write: 0, dir: -1, next: 187});
const reachable = new Set([0]);
for (const q of reachable) for (const edge of delta[q]) {
  if (edge.next !== 187) reachable.add(edge.next);
}
assert.equal(reachable.size, 187);

const ones = new Set();
let head = 0, state = 0;
function tapeWords() {
  let left = 0n, right = 0n;
  for (const cell of ones) {
    if (cell < head) left |= 1n << BigInt(head - 1 - cell);
    else right |= 1n << BigInt(cell - head);
  }
  return [state, left.toString(16), right.toString(16)];
}
for (let step = 1; step <= 15908; step++) {
  const {write, dir, next} = delta[state][Number(ones.has(head))];
  if (write) ones.add(head);
  else ones.delete(head);
  head += dir;
  state = next;
  if (step === 7954 || step === 15908) {
    const expected = step === 7954 ? [31, 'abd567ffffffff', 'fc8bf2a25']
                                   : [106, '555573ffffffffffffffff', '3f22fc'];
    assert.deepEqual(tapeWords(), expected);
    console.log('checkpoint', step, ...expected);
  }
}
const {cfg, sites, removed} = JSON.parse(source);
assert.equal(cfg.length, 3393);
assert.equal(sites.length, cfg.length);
assert.equal(new Set(removed).size, 0);
let maxJumps = 0;
for (let pc = 0; pc < cfg.length; pc++) {
  const chain = new Set();
  let cursor = pc;
  while (cfg[cursor][0] === 'jump') {
    assert.ok(!chain.has(cursor), 'cyclic jump chain');
    chain.add(cursor);
    cursor = cfg[cursor][1];
  }
  maxJumps = Math.max(maxJumps, chain.size);
}
assert.equal(maxJumps, 3);
console.log('187 working states, 374 arms, 1 halt arm, 187 graph-reachable working states');
console.log('source sites', sites.length, 'retained', sites.length - removed.length, 'longest jump chain', maxJumps);
