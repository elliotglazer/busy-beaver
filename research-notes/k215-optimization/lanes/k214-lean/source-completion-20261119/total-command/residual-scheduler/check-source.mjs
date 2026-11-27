import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';
import { check as checkTotal } from '../check-total-source.mjs';

// Source identities and bounded text checks only. No interpreter, Lean or replay.
export async function check(root) {
  const start=performance.now();
  const files=[];
  const read=async p=>{
    const b=await readFile(resolve(root,p));
    files.push({path:p,bytes:b.length,sha256:createHash('sha256').update(b).digest('hex')});
    return b.toString('utf8');
  };
  const accepted=JSON.parse(await read('review/champion-source-components-stage3-accepted-20261119.json'));
  assert.equal(files.at(-1).sha256,'78a91a21cafe0bca263f585bff031045d5aa811ceb666162e646b10bed158cb3');
  for(const p of [...accepted.frozen_inputs,...accepted.K214.source_modules,
    accepted.K214.handoff,accepted.K214.review,accepted.prior_source_acceptance]) {
    await read(p.path);assert.equal(files.at(-1).sha256,p.sha256,p.path);
  }
  const base='lanes/k214-lean/source-completion-20261119/total-command/';
  const locked=JSON.parse(await read(base+'source-check.json'));
  assert.equal(files.at(-1).sha256,'de16bea797d4eb9b5514ce56bb83de87ed28c9c7fb51929e09ea441f0d3d5031');
  const previous=await checkTotal(root);
  const currentPins=new Map(previous.files.map(x=>[x.path,x.sha256]));
  for(const p of locked.files) assert.equal(currentPins.get(p.path),p.sha256,p.path);
  for(const p of ['lanes/bb196-lean-build/pa196/M6/Source/Enumeration.lean',
    'lanes/bb196-lean-build/pa196/M6/Source/Determinism.lean',
    'lanes/bb196-lean-build/pa196/M6/Source/Semantics.lean']) await read(p);
  const names=['CommandWords','ResidualScheduler','FreshScheduler','FiniteSchedule'];
  const modules=[];const texts=new Map();const symbols=[];
  const clean=t=>t.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
  for(const name of names) {
    const p=base+'residual-scheduler/Champion/K214/Source/'+name+'.lean';
    const t=await read(p);texts.set(name,t);
    const code=clean(t);const deps=[...code.matchAll(/^(?:public )?import ([^\r\n]+)/gm)].map(m=>m[1]);
    assert.deepEqual(deps,['Champion.K214.Source.'+(name==='CommandWords'?'CommandScheduler':names[names.indexOf(name)-1])]);
    assert.ok(code.trimStart().startsWith('module'));
    assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max/.test(code),false,p);
    const defs=[...code.matchAll(/^(?:def|theorem|inductive) (\w+)/gm)].map(m=>m[1]);
    symbols.push(...defs);modules.push({module:'Champion.K214.Source.'+name,...files.at(-1),imports:deps,symbols:defs});
  }
  assert.equal(new Set(symbols).size,symbols.length,'duplicate new symbol');
  for(const old of previous.championImportClosure) {
    const oldText=clean(await read(old.path));
    for(const sym of symbols) assert.equal(new RegExp('^(?:def|theorem|inductive) '+sym+'\\b','m').test(oldText),false,
      `new name conflicts with ${old.path}: ${sym}`);
  }
  const audit=clean(await read(base+'residual-scheduler/ResidualSchedulerAudit.lean'));
  assert.equal(/\b(sorry|admit|axiom|unsafe)\s|native_decide|set_option\s+max/.test(audit),false);
  const probes=[...audit.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  assert.equal(probes.length,17);
  for(const [name,markers] of Object.entries({
    CommandWords:['executeWord cs out','.halted cs out','before.t+before.h=1','executeWord prefix s = .normal before'],
    ResidualScheduler:['termination_by pointer _ => pointer','decreasing_by exact positive_command_pointer_decreases raw',
      'executeWord (Enumeration.residual pointer) s','positive_total_command_steps n raw s',
      'hs\'.append ht','residualResultConfig n (executeResidual pointer s)'],
    FreshScheduler:['fresh_total_command_steps raw s','residual_steps (raw+1) (Enumeration.parse raw).next out',
      'Enumeration.word_candidate','executeWord ((c::cs) ++ Enumeration.residual tail) s'],
    FiniteSchedule:['executeSchedule count (n+1) out','candidate_steps n s','ih (n+1) out',
      'final = n+count','n < final ∧ final ≤ n+count',
      'executeSchedule completed n s = .normal (n+completed) before',
      'executeCandidate (n+completed) before = .halted tail out']
  })) for(const marker of markers) assert.ok(texts.get(name).includes(marker),name+': '+marker);
  const leanBytes=modules.reduce((n,x)=>n+x.bytes,0);
  const tokens=[...texts.values()].reduce((n,t)=>n+(clean(t).match(/\S+/g)||[]).length,0);
  assert.ok(leanBytes<3*1024*1024 && tokens<50000);
  return {status:'SOURCE_IDENTITIES_PASS_NOT_KERNEL',elapsedSeconds:(performance.now()-start)/1000,
    files,newModules:modules,futureAxiomProbes:probes,newLeanBytes:leanBytes,newLexicalTokens:tokens,
    previousSourceCheck:previous,oldCheckedChampionModules:previous.championImportClosure.length,
    newChampionModules:4,sourceRows:4363,newInstructionRows:0,serializedTraceTerms:0,
    boundsScope:'Static text/identity check; no actual source execution or generated numeric terms',
    builds:0,replays:0,remoteRequests:0,sourceExecution:0,
    leanStatus:'UNCOMPILED_AXIOMS_UNOBSERVED',cloudStatus:'UNOBSERVED_NO_REQUESTS',
    UNREGISTERED_SORRIES:{count:0,scope:'four new modules plus audit, textual'},
    DRAFT_IMPORT_VIOLATIONS:{count:0,scope:'new direct imports and prior checked Champion closure'},
    SEALED_THIS_TURN:[]};
}
