import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';
import { check as checkGuard } from '../check-source.mjs';

// Static instruction matching. No Lean execution or source/machine trace replay.
export async function check(root) {
  const started = performance.now();
  const guard = await checkGuard(root);
  assert.equal(guard.inputs.find(x => x.path.endsWith('/MPGuard.lean')).sha256,
    '30609af936e2e632332762004cbb980bfa93cf854dc81186513633f5c0a73624');
  const files = [];
  const read = async path => {
    const bytes = await readFile(resolve(root, path));
    files.push({ path, bytes: bytes.length,
      sha256: createHash('sha256').update(bytes).digest('hex') });
    return bytes.toString('utf8');
  };
  const prefix = 'lanes/k214-lean/source-completion-20261119/mp-command/Champion/K214/Source/';
  const names = ['MPField','MPPush','MPCopy','MPCons','MPStore','MPPrelude','MPSuccessPush','MPCommand','MPFetch'];
  const modules = {};
  for (const name of names) {
    const text = await read(prefix + name + '.lean');
    modules[name] = text;
    const code = text.replace(/\/-[\s\S]*?-\//g, '').replace(/--[^\n]*/g, '');
    assert.ok(code.trimStart().startsWith('module'));
    assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max/.test(code), false);
    const imports = [...code.matchAll(/^(?:public )?import (.+)$/gm)].map(m => m[1]);
    assert.ok(imports.every(x => /^M6\.Source\./.test(x) || x === 'PA196.Source.Readers' ||
      /^Champion\.K214\.Source\.(Program|AXCommand|MP\w+)$/.test(x)));
  }
  const source = JSON.parse(await read('lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'));
  const paths = source.map(row => row[0]);
  const locate = q => {
    const i = paths.findIndex(p => p.startsWith(q) || (q.startsWith(p) && /^0*$/.test(q.slice(p.length))));
    assert.ok(i >= 0);
    return i;
  };
  const after = q => {
    const i = q.lastIndexOf('0');
    return i < 0 ? null : locate(q.slice(0,i) + '1' + '0'.repeat(q.length-i-1));
  };
  const cut = (q, bit, depth) => {
    for (let i=q.length-1; i>=0; i--) if(q[i]===bit && --depth===0) return q.slice(0,i);
    throw new Error('unresolved source cut');
  };
  const actual = pc => {
    const [q,o,r] = source[pc];
    if(o==='CI') return ['inc',r,[after(q)]];
    if(o==='CD') return ['dec',r,[after(cut(q,'0',1)),after(q)]];
    if(o==='CB') return ['jump',null,[after(cut(q,'0',r))]];
    if(o==='CC') return ['jump',null,[locate(cut(q,'1',r))]];
    assert.equal(o,'CH'); return ['halt',null,[]];
  };
  const parseInstruction = (text, base=0, register=0) => {
    const tokens = text.replace(/\s*\+\s*/g,'+').replace(/[(),]/g,' ').trim().split(/\s+/);
    const op = tokens.shift().slice(1);
    assert.ok(['inc','dec','jump'].includes(op));
    const number = x => x === 'base' ? base : /^base\+\d+$/.test(x) ? base+Number(x.slice(5)) :
      x === 'r' ? register : (/^\d+$/.test(x) ? Number(x) : assert.fail('bad schema expression '+x));
    const r = op==='jump' ? null : number(tokens.shift());
    const targets=[];
    while(tokens.length) {
      const option = tokens.shift();
      if(option==='none') targets.push(null);
      else { assert.equal(option,'some'); targets.push(number(tokens.shift())); }
    }
    assert.equal(targets.length, op==='dec'?2:1);
    return [op,r,targets];
  };
  const expected = (text, count, base=0, register=0) => {
    const start = text.indexOf('def expected');
    assert.ok(start>=0);
    const equations = text.slice(start).split(/\n(?:private theorem|def Bound)/)[0];
    const rows = new Map([...equations.matchAll(/^\s*\| (\d+|_) => ([^\r\n]+)/gm)]
      .map(m=>[m[1],parseInstruction(m[2],base,register)]));
    return Array.from({length:count},(_,i)=>{const row=rows.get(String(i))??rows.get('_'); assert.ok(row);return row;});
  };
  const dependencyRoot='lanes/bb196-lean-build/pa196/';
  const unpairText=await read(dependencyRoot+'M6/Source/UnpairBinding.lean');
  const arrayText=unpairText.slice(unpairText.indexOf('#[')+2).split(']')[0];
  const unpair=arrayText.split('\n').filter(x=>x.trim().startsWith('.')).map(x=>parseInstruction(x));
  assert.equal(unpair.length,14);
  const push=expected(await read(dependencyRoot+'M6/Source/AXPushBinding.lean'),19);
  const copyText=await read(dependencyRoot+'M6/Source/CopyToT.lean');
  const popText=await read(dependencyRoot+'M6/Source/UnpairPartialSteps.lean');
  const timesText=await read(dependencyRoot+'M6/Source/AXTimes4.lean');
  for(const path of ['PA196/Source/Readers.lean','M6/Source/UnpairRelocation.lean',
    'M6/Source/AXPushParamSteps.lean','M6/Source/AXPairSteps.lean','M6/Source/AXCons.lean',
    'M6/Source/AXPushParam.lean','M6/Source/AXCode.lean','M6/Source/Cantor.lean']) await read(dependencyRoot+path);
  const relocate=(rows,offset)=>rows.map(([o,r,ts])=>[o,r,ts.map(t=>t===null?null:t+offset)]);
  const rename=r=>r===2?8:r===8?2:r===4?5:r===5?4:r;
  const field=unpair.map(([o,r,ts])=>[o,r===null?null:rename(r),ts.map(t=>t===null?4258:4244+t-3933)]);
  assert.match(modules.MPField,/relocation : UnpairRelocation := ⟨rename, by decide, 4244, 4258⟩/);
  const bindings=[
    ['field',4244,field,'MPField','Readers.Bound Program.sites relocation'],
    ['push',4258,relocate(push,4233),'MPPush','AXPushParam.Bound Program.sites 4233'],
    ['first_copy',4277,expected(copyText,7,4277,4),'MPCopy','CopyToT.Bound Program.sites 4 4277'],
    ['pop',4284,expected(popText,11,4284),'MPCons','UnpairPartial.Bound Program.sites 4284'],
    ['pair',4295,relocate(push.slice(6,16),4264),'MPCons','AXPair.Bound Program.sites 4264'],
    ['times_four',4305,expected(timesText,6,4305),'MPCons','AXTimes4.Bound Program.sites 4305'],
    ['success_push',4324,relocate(push,4299),'MPSuccessPush','AXPushParam.Bound Program.sites 4299'],
    ['last_copy',4343,expected(copyText,7,4343,4),'MPCopy','CopyToT.Bound Program.sites 4 4343'],
    ['return',4350,[['jump',null,[25]]],'MPCommand','resolveAt Program.sites 4350 = some (.jump (some 25))']
  ];
  const checked = new Map(guard.guardRows.map(x=>[x.pc,x.instruction]));
  const phases=[];
  for(const [name,base,rows,moduleName,binding] of bindings) {
    assert.ok(modules[moduleName].includes(binding));
    for(let j=0;j<rows.length;j++) {
      assert.deepEqual(rows[j],actual(base+j));
      assert.equal(checked.has(base+j),false);
      checked.set(base+j,rows[j]);
    }
    phases.push({name,first:base,last:base+rows.length-1,count:rows.length});
  }
  assert.deepEqual([...checked.keys()].sort((a,b)=>a-b),Array.from({length:107},(_,i)=>4244+i));
  const elapsedSeconds=(performance.now()-started)/1000;
  assert.ok(elapsedSeconds<25);
  assert.ok(files.reduce((s,x)=>s+x.bytes,0)+guard.inputs.reduce((s,x)=>s+x.bytes,0)<3*1024*1024);
  return {status:'SOURCE_BINDINGS_PASS_NOT_KERNEL',elapsedSeconds,phases,
    allMpRows:107,newMacroRows:94,existingGuardRows:13,guardStatus:guard.status,
    sourceTreeLeaves:guard.flattenedRows,files,
    leanInvocations:0,remoteInvocations:0,replayInvocations:0,
    claim:'Static schemas and source destinations only; unbounded correctness is the separate conventional argument and uncompiled Lean proof'};
}
