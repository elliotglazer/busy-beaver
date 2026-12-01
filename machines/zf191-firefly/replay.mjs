// node replay.mjs /path/to/upstream-git-clone
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const cwd = process.argv[2];
assert.ok(cwd, 'Pass the path to the upstream Git checkout.');
const pin = '375beaa2ebff6ff9b7fcb45723c13831a4f6e38e';
const git = (...args) => execFileSync('git', args, { cwd, maxBuffer: 8e6 });
const blob = path => git('show', pin + ':ZF191/' + path);
const sha = data => createHash('sha256').update(data).digest('hex');
const table = blob('data/zf191.tm');
assert.deepEqual(readFileSync(new URL('zf191.tm', import.meta.url)), table);
assert.equal(sha(table), 'e236558c14e3c4b16dbc260c042bf85942d2c59ceada4d44bd1646dea820e40d');
const source = blob('data/source.json');
const challenge = blob('ProofSources/ZF191/Challenge.lean').toString();
const normalized = challenge.replace(/(def literalRows[^\n]*\n)[\s\S]*?\n\]/, 'TABLE')
  .replaceAll('191', '192').replace(/\s+/g, ' ').trim();
// Compute the same digest on Chang's 88c1fdbb ZF192/ProofSources/ZF192/Challenge.lean.
assert.equal(sha(normalized), '6c1b4e3ca2a900bd25b822a026565c70bae8e4d305d557c2c4906b02348294ff');
assert.equal(sha(source), 'be10c4e92d85f977e774830122589b816b2cb7f40adaa5d0becfde7d38bd6d70');
for (const [path, expected] of Object.entries({
  Support: 'd69009e706bc559de64dad488d7b241f13e60f1f',
  Vendor: 'c2730600e8f9408fa70b0886a83fda201cdb47c4',
})) assert.equal(git('rev-parse', pin + ':ZF191/' + path).toString().trim(), expected);

const delta = Array.from({length: 191}, () => []);
let haltArms = 0;
for (const line of table.toString().trim().split('\n')) {
  const match = /^(\d+) ([01]) ([01]) ([LR]) (\d+)$/.exec(line);
  assert.ok(match);
  const [, q, read, write, move, next] = match;
  assert.ok(+q < 191 && +next <= 191 && !delta[q][read]);
  delta[q][read] = {write: +write, dir: move === 'R' ? 1 : -1, next: +next};
  if (+next === 191) haltArms++;
}
assert.ok(delta.every(row => row[0] && row[1]));
assert.equal(haltArms, 2);
const reachable = new Set([0]);
for (const q of reachable) for (const edge of delta[q]) {
  if (edge.next !== 191) reachable.add(edge.next);
}
assert.equal(reachable.size, 191);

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
for (let step = 1; step <= 15902; step++) {
  const {write, dir, next} = delta[state][Number(ones.has(head))];
  if (write) ones.add(head);
  else ones.delete(head);
  head += dir;
  state = next;
  if (step === 7951 || step === 15902) {
    const expected = step === 7951 ? [31, '157aacfffffffff4', '7e45f951']
                                   : [111, '555573ffffffffffffffff', '3f22fc'];
    assert.deepEqual(tapeWords(), expected);
    console.log('checkpoint', step, ...expected);
  }
}
const {cfg, sites, removed} = JSON.parse(source);
assert.equal(cfg.length, 3689);
assert.equal(sites.length, cfg.length);
assert.equal(new Set(removed).size, 310);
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
console.log('191 working states, 382 arms, 2 halt arms, 191 graph-reachable working states');
console.log('source sites', sites.length, 'retained', sites.length - removed.length, 'longest jump chain', maxJumps);
