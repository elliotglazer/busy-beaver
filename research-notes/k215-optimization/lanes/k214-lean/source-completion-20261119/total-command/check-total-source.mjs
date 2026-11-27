import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';
import { check as checkMP } from '../mp-command/check-mp-source.mjs';

// Static bytes, imports and previous literal row comparison; never runs Lean
// or a source/machine trace. The conventional proof is reviewed separately.
export async function check(root) {
  const started = performance.now();
  const files = [];
  const read = async name => {
    const bytes = await readFile(resolve(root, name));
    files.push({ path: name, bytes: bytes.length,
      sha256: createHash('sha256').update(bytes).digest('hex') });
    return bytes.toString('utf8');
  };
  const base = 'lanes/k214-lean/source-completion-20261119/';
  const mp = JSON.parse(await read(base + 'mp-command/handoff.json'));
  assert.equal(files.at(-1).sha256,
    '428b84ded727c2ce987e548317e7cdc0a83f4c64219df948cb9d8073d2ca42e1');
  for (const pin of [...mp.moduleMap, mp.guardModule]) {
    await read(pin.path);
    assert.equal(files.at(-1).sha256, pin.sha256, `prior helper changed: ${pin.path}`);
  }
  const expected = {
    'targets/champions-manifest.json': '9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
    'lanes/champion-lean-build/project/Champion/K214/Meaning.lean': '587857d18aac43823429ea6e69f7b4b6c807c5f7e2b45b6f1d2f009d0a679f56',
    'lanes/champion-lean-build/project/Champion/K214/BlankHalts.lean': '19add7671b673a7cf6a5d2a04363b17ab7e0323d5b971b13c4e0ed5482593c14',
    'lanes/champion-lean-build/project/Champion/K214/BlankNonhalting.lean': 'ec11c72c354c43901f9caac878461a82ab86ef01e09ab7d026c4af5bfc806c3b',
    'lanes/k214-lean/Source/AXCommand.lean': '659cc92b2cb62182bc4ef76100064628e39020874087edb04674b7e9d521c3c7',
    'lanes/k214-lean/Source/ShiftCommand.lean': '373746e69f5091e437fb71aff613bfc9ac11cd59ba22943b43dedea44944fed0',
    'lanes/k214-lean/Semantic/NumericShift.lean': '85326ffd59144e65595ed6c9a00c7b6a2c4c36e3570039f40143000b37a4c2db',
    'lanes/bb196-lean-build/pa196/M6/Source/Enumeration.lean': 'ad4c8114db396437df2dce651efe76621b8ed37320abdfd14faf87609f9b41f8'
  };
  for (const [name, hash] of Object.entries(expected)) {
    await read(name);
    assert.equal(files.at(-1).sha256, hash, `pinned input changed: ${name}`);
  }
  const overrides = new Map(mp.moduleMap.map(x => [x.module,x.path]));
  overrides.set(mp.guardModule.module,mp.guardModule.path);
  const newNames = ['TotalCommand','CommandScheduler'];
  for (const name of newNames) overrides.set('Champion.K214.Source.'+name,
    base+'total-command/Champion/K214/Source/'+name+'.lean');
  const queue = newNames.map(x => 'Champion.K214.Source.'+x);
  const seen = new Set();
  const closure = [];
  const external = new Set();
  const clean = text => text.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
  while (queue.length) {
    const name = queue.shift();
    if (seen.has(name)) continue;
    seen.add(name);
    const filename = overrides.get(name) ||
      'lanes/champion-lean-build/project/'+name.replaceAll('.','/')+'.lean';
    const code = clean(await read(filename));
    const pin = files.at(-1);
    const imports = [...code.matchAll(/^(?:public )?import ([^\r\n]+)/gm)].map(x => x[1].trim());
    assert.ok(imports.every(x => !/Provider|\.Targets\.|BlankHalts|BlankNonhalting/.test(x)),
      'quarantined import in '+name);
    closure.push({ module:name,...pin,imports });
    for (const imp of imports) {
      if (imp.startsWith('Champion.K214.')) queue.push(imp);
      else external.add(imp);
    }
    if (newNames.some(n => name === 'Champion.K214.Source.'+n)) {
      assert.ok(code.trimStart().startsWith('module'));
      assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max/.test(code),false);
      assert.equal(/BlankHalts|BlankNonhalting|Provider|\.Targets\./.test(code),false);
      if (name.endsWith('.TotalCommand')) {
        for (const consumer of ['shift_command_steps n l tail s hseed',
          'mp_command_steps n l x tail s hseed','ax_command_steps n l c x y tail s hseed',
          'encode_parsed_command (FetchDispatch.seed n l)',
          'Enumeration.parse_next_le raw']) assert.ok(code.includes(consumer));
      } else {
        assert.equal((code.match(/:= total_command_steps n l s/g)||[]).length,2);
        assert.ok(code.includes('halted_command_steps n l s hs'));
        assert.ok(code.includes('normal_command_steps n l s out hs'));
      }
    }
  }
  for (const imp of [...external].sort()) {
    if (imp.startsWith('M6.') || imp.startsWith('PA196.'))
      await read('lanes/bb196-lean-build/pa196/'+imp.replaceAll('.','/')+'.lean');
  }
  for (const name of ['AXCommand','ShiftCommand']) {
    const lane = files.find(x => x.path === 'lanes/k214-lean/Source/'+name+'.lean');
    const canonical = closure.find(x => x.module === 'Champion.K214.Source.'+name);
    assert.equal(canonical.sha256,lane.sha256);
  }
  const previousRows = await checkMP(root);
  return {
    status:'SOURCE_IDENTITIES_PASS_NOT_KERNEL',
    elapsedSeconds:(performance.now()-started)/1000,
    files, championImportClosure:closure, externalImports:[...external].sort(),
    previousRowCheck:previousRows,
    sourceReviewScope:'New composition and exact imports; prior literal Program/MP identities rechecked statically',
    sourceExecution:0, builds:0, replays:0, remoteRequests:0, serializedTraceTerms:0,
    leanStatus:'UNCOMPILED_AXIOMS_UNOBSERVED', cloudStatus:'UNOBSERVED_NO_REQUESTS',
    UNREGISTERED_SORRIES:{count:0,scope:'two new modules'},
    DRAFT_IMPORT_VIOLATIONS:{count:0,scope:'checked Champion import closure'},
    SEALED_THIS_TURN:[]
  };
}
