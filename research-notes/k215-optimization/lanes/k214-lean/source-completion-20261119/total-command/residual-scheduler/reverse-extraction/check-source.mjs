import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';
import { check as checkResidual } from '../check-source.mjs';

// Text/byte checks only. The source step and all proof bodies are never executed.
export async function check(root) {
  const start=performance.now();const files=[];const texts=new Map();
  const read=async p=>{
    if(texts.has(p))return texts.get(p);
    const b=await readFile(resolve(root,p));
    files.push({path:p,bytes:b.length,sha256:createHash('sha256').update(b).digest('hex')});
    const t=b.toString('utf8');texts.set(p,t);return t;
  };
  const prior='lanes/k214-lean/source-completion-20261119/total-command/residual-scheduler/';
  const base=prior+'reverse-extraction/';
  const handoff=JSON.parse(await read(prior+'handoff.json'));
  assert.equal(files.at(-1).sha256,'28131a00c88136d1c55b95cd06e3ba1c542364f286e3850cbcbb0424ecccf605');
  for(const p of [...handoff.moduleMap,...handoff.documentation,handoff.rootPriorAcceptance,
    handoff.priorTotalCommandHandoff]) {
    await read(p.path);assert.equal(files.find(x=>x.path===p.path).sha256,p.sha256,p.path);
  }
  const locked=JSON.parse(texts.get(prior+'source-check.json'));
  const previous=await checkResidual(root);
  const currentPins=new Map(previous.files.map(x=>[x.path,x.sha256]));
  for(const p of locked.files)assert.equal(currentPins.get(p.path),p.sha256,p.path);
  const semanticsPath='lanes/bb196-lean-build/pa196/M6/Source/Semantics.lean';
  const determinismPath='lanes/bb196-lean-build/pa196/M6/Source/Determinism.lean';
  const sem=await read(semanticsPath);const det=await read(determinismPath);
  for(const p of [semanticsPath,determinismPath])
    assert.equal(files.find(x=>x.path===p).sha256,currentPins.get(p),p);
  assert.ok(sem.includes('match c.control with'));
  assert.ok(sem.includes('| _ => c'));
  assert.ok(sem.includes('| cons : Steps sites n (step sites a) b → Steps sites (n + 1) a b'));
  assert.ok(det.includes('∃ n r, Steps sites n c ⟨.halted,r⟩'));
  const names=['ScheduleProgress','SourceHaltExtraction','ResidualHaltExtraction'];
  const clean=t=>t.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
  const modules=[];const declarations=[];const binders=[];
  for(const name of names) {
    const p=base+'Champion/K214/Source/'+name+'.lean';const code=clean(await read(p));
    assert.ok(code.trimStart().startsWith('module'));
    assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max|^variable\b/m.test(code),false,p);
    const imports=[...code.matchAll(/^(?:public )?import ([^\r\n]+)/gm)].map(m=>m[1]);
    const expected={ScheduleProgress:['Champion.K214.Source.FiniteSchedule'],
      SourceHaltExtraction:['Champion.K214.Source.ScheduleProgress','M6.Source.Determinism'],
      ResidualHaltExtraction:['Champion.K214.Source.SourceHaltExtraction']}[name];
    assert.deepEqual(imports,expected);
    const exported=[];
    for(const d of code.matchAll(/^theorem (\w+)([^]*?)(?=^theorem |^end )/gm)) {
      exported.push(d[1]);const full=d[2].split(':=')[0];let i=0;const rows=[];
      while(i<full.length) {
        while(i<full.length&&/\s/.test(full[i]))i++;
        const open=full[i],close={'(':')','{':'}','[':']'}[open];if(!close)break;
        assert.notEqual(open,'[','unexpected instance input');
        let depth=0,j=i;
        do {if(full[j]===open)depth++;if(full[j]===close)depth--;j++;}while(depth&&j<full.length);
        assert.equal(depth,0);const g=full.slice(i+1,j-1);const colon=g.indexOf(':');assert.ok(colon>0);
        const typ=g.slice(colon+1).trim().replace(/\s+/g,' ');
        const data=/^(Nat|Registers|Configuration|PA196\.Commands\.Store|Array Site)$/.test(typ);
        const classification=data?'DATA':/^Steps /.test(typ)?'ACTUAL_SOURCE_TRACE':
          /^M6\.Source\.Halts /.test(typ)?'ACTUAL_SOURCE_HALTING':
          /^executeSchedule |^executeResidual /.test(typ)?'COMPUTED_RESULT_SELECTION':
          typ==='t ≤ m'?'ARITHMETIC_BOUND':null;
        assert.ok(classification,`unclassified ${d[1]}: ${typ}`);
        for(const binder of g.slice(0,colon).trim().split(/\s+/))rows.push({module:name,
          declaration:d[1],binder,type:typ,implicit:open==='{',classification});
        i=j;
      }
      declarations.push({module:name,name:d[1],inputs:rows});binders.push(...rows);
    }
    modules.push({module:'Champion.K214.Source.'+name,...files.find(x=>x.path===p),imports,exports:exported});
  }
  assert.equal(declarations.length,13);
  const allNames=declarations.map(x=>x.name);assert.equal(new Set(allNames).size,13);
  const oldModules=[...previous.previousSourceCheck.championImportClosure,...previous.newModules];
  for(const p of oldModules) {
    const code=clean(await read(p.path));
    for(const name of allNames)assert.equal(new RegExp('^(?:theorem|def|inductive) '+name+'\\b','m').test(code),false,name);
  }
  const audit=clean(await read(base+'ReverseExtractionAudit.lean'));
  assert.equal(/\b(sorry|admit|axiom|unsafe)\s|native_decide|set_option\s+max/.test(audit),false);
  const probes=[...audit.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  assert.equal(probes.length,13);
  const totalBytes=modules.reduce((n,x)=>n+x.bytes,0);
  const tokens=modules.reduce((n,x)=>n+(clean(texts.get(x.path)).match(/\S+/g)||[]).length,0);
  assert.ok(totalBytes<3*1024*1024&&tokens<50000);
  return {status:'SOURCE_IDENTITIES_AND_BINDERS_PASS_NOT_KERNEL',elapsedSeconds:(performance.now()-start)/1000,
    files,newModules:modules,declarations,binderRows:binders,
    binderCounts:binders.reduce((o,x)=>(o[x.classification]=(o[x.classification]||0)+1,o),{}),
    futureAxiomProbes:probes,newLeanBytes:totalBytes,newLexicalTokens:tokens,
    priorSourceCheck:previous,priorChampionModules:oldModules.length,newChampionModules:3,
    sourceRows:4363,newInstructionRows:0,serializedTraceTerms:0,
    sourceSemanticsChecked:'Actual halted branch is absorbing; Steps/run/Halts inspected and pinned',
    sourceExecution:0,builds:0,replays:0,remoteRequests:0,
    leanStatus:'UNCOMPILED_AXIOMS_UNOBSERVED',cloudStatus:'UNOBSERVED_NO_REQUESTS',
    UNREGISTERED_SORRIES:{count:0,scope:'three new modules and audit, textual'},
    DRAFT_IMPORT_VIOLATIONS:{count:0,scope:'new and prior checked Champion closure'},SEALED_THIS_TURN:[]};
}
