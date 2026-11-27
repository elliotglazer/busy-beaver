import { readFile, readdir } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';

// Static bytes, source declarations and imports only. No Lean or source interpreter.
export async function check(root) {
  const started=performance.now(),files=[];
  const base='lanes/k214-lean/source-completion-20261119/proof-words';
  const read=async path=>{
    const b=await readFile(resolve(root,path));
    const p={path,bytes:b.length,sha256:createHash('sha256').update(b).digest('hex')};
    files.push(p);return b.toString('utf8');
  };
  const pin=async p=>{await read(p.path);assert.equal(files.at(-1).sha256,p.sha256,p.path);};
  const accepted=JSON.parse(await read('review/k214-residual-scheduler-source-accepted-20261119.json'));
  assert.equal(files.at(-1).sha256,'ede3caf38d2cd6da5ae06be51586312a057e37c80f11f8cc169c1088598e8601');
  for(const p of [...accepted.champion_import_order,...accepted.frozen_inputs,
    accepted.source_handoff,accepted.source_proof,accepted.producer_receipt,
    accepted.root_review,accepted.root_binder_audit,...accepted.extra_sources_read]) await pin(p);
  for(const path of ['lanes/k214-lean/native-canonical-calculus-adapter.txt',
    'lanes/k214-lean/source-dependencies.txt',
    'lanes/bb196-lean-build/pa196/M6/Source/Cantor.lean',
    'lanes/bb196-lean-build/pa196/M6/Source/AXCode.lean',
    'lanes/bb196-lean-build/pa196/PA196/Logic/Basic.lean',
    'lanes/bb196-lean-build/pa196/PA196/Commands/Store.lean',
    'lanes/bb196-lean-build/pa196/PA196/Commands/Words.lean',
    'lanes/bb196-lean-build/pa196/PA196/Commands/Selectors.lean',
    'lanes/bb196-lean-build/pa196/PA196/Commands/HeadSelectors.lean']) await read(path);
  const clean=t=>t.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
  const names=['NativeWords','NativeRowWords','ResetRowWords'],modules=[],declarations=[];
  const imports=[['Champion.K214.Source.CommandWords'],['Champion.K214.Source.NativeWords'],
    ['Champion.K214.Source.NativeRowWords','Champion.K214.Source.FreshScheduler']];
  const texts={};
  for(const [i,name] of names.entries()) {
    const path=base+'/Champion/K214/Source/'+name+'.lean';
    const raw=await read(path),code=clean(raw);texts[name]=code;
    const deps=[...code.matchAll(/^public import ([^\r\n]+)/gm)].map(m=>m[1]);
    assert.deepEqual(deps,imports[i]);
    assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max/.test(code),false,path);
    assert.equal(/PA196\.Logic\.Derivation|C222|SourceHaltExtraction|ScheduleProgress|ResidualHaltExtraction/.test(code),false,path);
    modules.push({module:'Champion.K214.Source.'+name,...files.at(-1),imports:deps});
    for(const m of raw.matchAll(/^(def|theorem) (\w+)([\s\S]*?)(?: :=|(?=\n  \|))/gm)) {
      const header=m[3];let depth=0,start=-1,groups=[],end=-1;
      for(let j=0;j<header.length;j++) {
        const c=header[j];
        if(c==='('||c==='{'||c==='['){if(depth===0)start=j;depth++;}
        else if(c===')'||c==='}'||c===']'){depth--;if(depth===0)groups.push(header.slice(start+1,j));}
        else if(c===':'&&depth===0){end=j;break;}
      }
      assert.ok(end>=0,m[2]);
      const binders=groups.flatMap(g=>{
        const sep=g.indexOf(':');assert.ok(sep>=0,g);
        const type=g.slice(sep+1).trim();
        const kind=/^(Nat|PA196\.Commands\.Store|HeadRow|List Enumeration\.Command|List Nat)$/.test(type)
          ?'data':m[2]==='append_normal'?'compositional_execution_equality':'source_arithmetic_condition';
        return g.slice(0,sep).trim().split(/\s+/).map(name=>({name,type,kind}));
      });
      declarations.push({kind:m[1],name:'K214.Source.ProofWords.'+m[2],path,
        line:raw.slice(0,m.index).split('\n').length,statement:m[1]+' '+m[2]+m[3],binders});
    }
  }
  const markers={
    NativeWords:['nativeAxOutput 0 0 0 s','(nativeHeads s.d s.h 0 s.d s.h ++ [s.t]).foldr pair s.w',
      'universal_ge_two d h','implication_zero_iff t 1','implication_zero_iff (wal 1 0) 0',
      'if a=1 then .halted [] ⟨0,w,0,0⟩'],
    NativeRowWords:['.normal ⟨nativeHead5 D H,w,0,0⟩','.normal ⟨head4 H D A,w,0,0⟩',
      '.normal ⟨head3 H D A,w,0,0⟩','u+(a-u)=a','(hu : u ≤ a)',
      '(hca : c ≠ a) (hcb : c ≠ b)','(nativeHeads b a c 0 0++[0]).foldr pair w'],
    ResetRowWords:['| h5 => exact select_head5 D H A t w','(resetStore s).w,0,0',
      'Enumeration.word_candidate','executeCandidate_normal_iff','candidate_normal_steps',
      'commandConfig 25 (headCandidate row D H A+1) 0 0','exact detector _ _']
  };
  for(const [name,list] of Object.entries(markers)) for(const marker of list)
    assert.ok(texts[name].includes(marker),name+': '+marker);
  const audit=clean(await read(base+'/ProofWordsAudit.lean'));
  const theorems=declarations.filter(x=>x.kind==='theorem');
  const probes=[...audit.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  assert.deepEqual(probes,theorems.map(x=>x.name));
  assert.equal(theorems.length,30);
  await read(base+'/source-proof.txt');
  const listArtifacts=async dir=>{
    const output=[];
    for(const e of await readdir(resolve(root,dir),{withFileTypes:true})) {
      if(e.isDirectory())output.push(...await listArtifacts(dir+'/'+e.name));
      else {const b=await readFile(resolve(root,dir,e.name));
        output.push({path:dir+'/'+e.name,bytes:b.length,lexicalTokens:(b.toString('utf8').match(/\S+/g)||[]).length});}
    }return output;
  };
  const artifacts=await listArtifacts(base);
  assert.ok(artifacts.reduce((n,x)=>n+x.bytes,0)<3*1024*1024);
  assert.ok(artifacts.reduce((n,x)=>n+x.lexicalTokens,0)<50000);
  assert.ok((performance.now()-started)/1000<25);
  const counts={};for(const d of theorems)for(const b of d.binders)counts[b.kind]=(counts[b.kind]||0)+1;
  return {status:'STATIC_SOURCE_IDENTITIES_PASS_PENDING_INDEPENDENT_REVIEW_AND_LEAN',
    elapsedSeconds:(performance.now()-started)/1000,files,modules,declarations,theoremBinderCounts:counts,
    futureAxiomProbes:probes,acceptedPriorChampionModules:accepted.champion_import_order.length,
    newChampionModules:3,newTheorems:theorems.length,artifacts,
    newInstructionRows:0,serializedTraceTerms:0,builds:0,replays:0,sourceExecution:0,remoteRequests:0,
    leanStatus:'UNCOMPILED_AXIOMS_UNOBSERVED',cloudStatus:'UNOBSERVED_NO_REQUESTS',
    claim:'Concrete native reset/row words and one actual candidate-source consumer; no calculus compiler',
    UNREGISTERED_SORRIES:{count:0,scope:'new modules and audit textual scan'},
    DRAFT_IMPORT_VIOLATIONS:{count:0,scope:'new imports plus pinned accepted Champion closure'},
    SEALED_THIS_TURN:[]};
}
