import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import assert from 'node:assert/strict';

// Bounded source identities only. This does not run Lean or a machine trace.
export async function check(root = fileURLToPath(new URL('../../../', import.meta.url))) {
  const started = performance.now();
  const inputs = [];
  const read = async (name) => {
    const bytes = await readFile(resolve(root, name));
    inputs.push({ path: name, bytes: bytes.length,
      sha256: createHash('sha256').update(bytes).digest('hex') });
    return bytes.toString('utf8');
  };
  const sourcePath = 'lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json';
  const source = JSON.parse(await read(sourcePath));
  assert.equal(inputs.at(-1).sha256,
    'cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb');
  const program = await read('lanes/k214-lean/Source/Program.lean');
  assert.equal(program, await read('lanes/champion-lean-build/project/Champion/K214/Source/Program.lean'));
  const nodes = new Map();
  for (const match of program.matchAll(/^def (node\d+) : Tree := (.+)$/gm)) {
    const tokens = match[2].match(/\.\w+|node\d+|\d+|[()]/g);
    let position = 0;
    const parseOp = () => {
      if (tokens[position] === '(') {
        position++;
        const op = parseOp();
        assert.equal(tokens[position++], ')');
        return op;
      }
      const kind = tokens[position++];
      const tags = { '.inc': 'CI', '.dec': 'CD', '.breakTo': 'CB', '.continueTo': 'CC', '.halt': 'CH' };
      assert.ok(kind in tags);
      return { op: tags[kind], r: kind === '.halt' ? 0 : Number(tokens[position++]) };
    };
    const parse = () => {
      const token = tokens[position++];
      if (token === '(') {
        const tree = parse();
        assert.equal(tokens[position++], ')');
        return tree;
      }
      if (token === '.node') return { left: parse(), right: parse() };
      if (token === '.leaf') return parseOp();
      assert.ok(nodes.has(token), `undefined tree ${token}`);
      return nodes.get(token);
    };
    nodes.set(match[1], parse());
    assert.equal(position, tokens.length);
  }
  const treeName = program.match(/^def trie : Tree := (node\d+)$/m)?.[1];
  assert.ok(nodes.has(treeName));
  const flattened = [];
  const flatten = (tree, prefix) => {
    if ('op' in tree) flattened.push([prefix, tree.op, tree.r]);
    else { flatten(tree.left, prefix + '0'); flatten(tree.right, prefix + '1'); }
  };
  flatten(nodes.get(treeName), '');
  // CH has an ignored payload in the source JSON; compare only its actual operation.
  assert.deepEqual(flattened.map(([p,o,r]) => [p,o,o === 'CH' ? 0 : r]),
    source.map(([p,o,r]) => [p,o,o === 'CH' ? 0 : r]));
  assert.equal(flattened.length, 4363);
  const paths = source.map(row => row[0]);
  const locate = q => {
    const i = paths.findIndex(p => p.startsWith(q) ||
      (q.startsWith(p) && /^0*$/.test(q.slice(p.length))));
    assert.ok(i >= 0, `unresolved path ${q}`);
    return i;
  };
  const after = q => {
    const i = q.lastIndexOf('0');
    return i < 0 ? null : locate(q.slice(0, i) + '1' + '0'.repeat(q.length - i - 1));
  };
  const cut = (q, bit, depth) => {
    for (let i = q.length - 1; i >= 0; i--)
      if (q[i] === bit && --depth === 0) return q.slice(0, i);
    throw new Error(`invalid cut ${q}`);
  };
  const resolved = pc => {
    const [q, op, r] = source[pc];
    if (op === 'CI') return ['inc', r, [after(q)]];
    if (op === 'CD') return ['dec', r, [after(cut(q, '0', 1)), after(q)]];
    if (op === 'CB') return ['jump', null, [after(cut(q, '0', r))]];
    if (op === 'CC') return ['jump', null, [locate(cut(q, '1', r))]];
    assert.equal(op, 'CH');
    return ['halt', null, []];
  };
  const helper = await read('lanes/k214-lean/source-completion-20261119/MPGuard.lean');
  const bindings = [];
  for (const match of helper.matchAll(/private theorem row_(\d+) : resolveAt Program\.sites (\d+) = some \(\.(dec|inc|jump) (.*?)\) := by/g)) {
    const pc = Number(match[1]);
    assert.equal(pc, Number(match[2]));
    const operands = [...match[4].matchAll(/\d+/g)].map(x => Number(x[0]));
    const row = match[3] === 'jump' ? ['jump', null, operands] : [match[3], operands[0], operands.slice(1)];
    assert.deepEqual(row, resolved(pc));
    bindings.push({ pc, instruction: row });
  }
  assert.deepEqual(bindings.map(x => x.pc), Array.from({ length: 13 }, (_, i) => 4311 + i));
  const code = helper.replace(/\/-[\s\S]*?-\//g, '').replace(/--[^\n]*/g, '');
  assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max/.test(code), false);
  assert.deepEqual([...code.matchAll(/^public import (.+)$/gm)].map(x => x[1]),
    ['M6.Source.Determinism', 'Champion.K214.Source.Program']);
  const manifest = JSON.parse(await read('targets/champions-manifest.json'));
  const anchors = manifest.anchors.filter(a => a.id.startsWith('K214_'));
  for (const anchor of anchors) {
    await read(anchor.path);
    assert.equal(inputs.at(-1).sha256, anchor.full_file_sha256);
    assert.equal(anchor.state, 'DRAFT_SORRY');
  }
  const meaning = manifest.definitions.find(d => d.module === 'Champion.K214.Meaning');
  await read(meaning.path);
  assert.equal(inputs.at(-1).sha256, meaning.sha256);
  const elapsedSeconds = (performance.now() - started) / 1000;
  assert.ok(elapsedSeconds < 25);
  assert.ok(inputs.reduce((sum, item) => sum + item.bytes, 0) < 3 * 1024 * 1024);
  return { status: 'SOURCE_CHECK_PASS_NOT_KERNEL', elapsedSeconds,
    flattenedRows: flattened.length, guardRows: bindings,
    sourcePremises: ['t : Nat', 'h : Nat', 'f : M6.Source.Registers'],
    excessPremises: 0, draftAnchorsUnchanged: anchors.map(a => a.export),
    inputs, leanInvocations: 0, remoteInvocations: 0, replayInvocations: 0 };
}
