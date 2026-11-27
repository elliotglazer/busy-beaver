import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';

// Independent byte/import audit only. No Lean, Python producer or proof replay.
export async function check(root) {
  const started = performance.now();
  const pins = [];
  const texts = new Map();
  const read = async name => {
    if (texts.has(name)) return texts.get(name);
    const bytes = await readFile(resolve(root,name));
    pins.push({path:name,bytes:bytes.length,
      sha256:createHash('sha256').update(bytes).digest('hex')});
    const text=bytes.toString('utf8'); texts.set(name,text); return text;
  };
  const base='lanes/pra-lean/source-completion-20261119/positive-instance/';
  const term=base+'function-term/';
  const prefix='Champion/PRA243/Proof/EquationCompiler/';
  const expected={
    [term+prefix+'FunctionCodes.lean']:'d4662d6ca70afc1c5f20930ccca90cd21c8c5a67d3775a057798f81d13d55eae',
    [term+prefix+'TermCompilation.lean']:'915541a7eacf04b60a8366814def255ff909eb0e9810b66dfbf7c7a7b476cea8',
    [term+'source-proof.txt']:'21312d6b90b7d7d20b8d8a1db1d856d321d60a2dfcad1799db2bb288c1db72dd',
    [term+'FunctionTermAudit.lean']:'2cd528c33394f346a960a2421ea962205a5c99630f60e868404836d73c5aa56d',
    [base+prefix+'HornEquality.lean']:'69771b69a40e6cb4d94b1d00e7b266c95849d07eef4f3128e98a290aea6939f8',
    [base+prefix+'PackedTuples.lean']:'198428d0bd304803de07bbe5372ca15486c0dcf718e0c1db5904d367fb9d8ed2',
    'lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean':'4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2',
    'targets/champions-manifest.json':'9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
    'lanes/pra-machine/compiler-construction.txt':'94bc6e11301cb84cee5b3ca644079df53c8adc8b01a455f5837a43eae49639c2',
    'lanes/pra-machine/equation-calculus.txt':'dfeba48be767cea3d90e643e445c73e27a61371c645e13c31d84caa51830187e',
    'lanes/pra-machine/pra12_compiler.py':'fae3919cd5043bf2e86b8843677d5f10d264885407bd3e79ef31cde0d3c9f258',
    'lanes/pra-machine/pra12_equation_compiler.py':'d2b62e9311dbc82a81b374ecbda512dd6e74c711307e4e44cb1ad8950ac8ef69',
    'lanes/pra-machine/pra12_equations.py':'cb32e133927e80a6fd704162ebb1423aba1a4ae6f6653db576a6b02e57a605c2'
  };
  for(const [name,hash] of Object.entries(expected)) {
    await read(name);
    assert.equal(pins.find(x=>x.path===name).sha256,hash,name);
  }
  const manifest=JSON.parse(texts.get('targets/champions-manifest.json'));
  for(const entry of [...manifest.definitions,...manifest.anchors]) {
    await read(entry.path);
    assert.equal(pins.find(x=>x.path===entry.path).sha256,
      entry.full_file_sha256||entry.sha256,entry.path);
  }
  const forbidden=new Set(manifest.anchors.flatMap(x=>[x.module,x.provider_module]));
  const sourcePaths=[term+prefix+'FunctionCodes.lean',term+prefix+'TermCompilation.lean',
    term+'FunctionTermAudit.lean',base+prefix+'HornEquality.lean',base+prefix+'PackedTuples.lean',
    'lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean'];
  const imports=[];
  for(const p of sourcePaths) {
    const code=texts.get(p).replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
    assert.equal(/\b(sorry|admit|axiom|unsafe)\s|native_decide|set_option\s+max/.test(
      code.replace(/^\s*\| axiom.*$/gm,'')),false,p);
    const deps=[...code.matchAll(/^(?:public )?import ([^\r\n]+)/gm)].map(x=>x[1].trim());
    assert.ok(deps.every(x=>!forbidden.has(x)),p);
    imports.push({path:p,imports:deps});
  }
  const fc=texts.get(term+prefix+'FunctionCodes.lean');
  const tc=texts.get(term+prefix+'TermCompilation.lean');
  assert.equal((fc.match(/^def /gm)||[]).length+(tc.match(/^def /gm)||[]).length,12);
  for(const exact of ['compose (functionCode h) (pairing left (compose left right))',
    '(pairing identity zero)','| 0 => compose raw zero',
    'eqTrans (Derivation.assoc raw zero v) (composeSecondEq (Derivation.zero v) raw)'])
    assert.ok(fc.includes(exact),exact);
  for(const exact of ['eqSymm (projectionEquation',
    'eqSymm (nullaryConstancy f',
    '(fun i => termSubstitution (args i) sigma)',
    'eqTrans (termSubstitution s sigma)',
    'composeFirstEq earlier (pack (k + 1)',
    'eqSymm (termSubstitution t sigma)',
    '| 0, g, fs, _ => nullaryComposition m g fs'])
    assert.ok(tc.includes(exact),exact);
  return {status:'INDEPENDENT_SOURCE_IDENTITIES_PASS_NOT_KERNEL',
    elapsedSeconds:(performance.now()-started)/1000,pins,imports,
    actualNewDefinitions:12,frozenAnchorPinsMatched:8,frozenMeaningPinsMatched:3,
    sourceExecution:0,proofReplay:0,numericEvaluation:0,serializedTraceTerms:0,
    builds:0,remoteRequests:0,producerEdits:0,
    statementProofReview:'Conventional review is in review.txt; static checks do not certify proofs',
    leanStatus:'NOT_COMPILED_AXIOMS_UNOBSERVED',cloudStatus:'UNOBSERVED_NO_REQUESTS'};
}
