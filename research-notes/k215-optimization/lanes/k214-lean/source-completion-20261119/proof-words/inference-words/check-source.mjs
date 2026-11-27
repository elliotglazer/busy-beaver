import { readFile, readdir } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';

// Only bytes, lexical declarations and actual import traversal. No interpreter or Lean.
export async function check(root) {
  const started=performance.now(),files=[],texts=new Map();
  const base='lanes/k214-lean/source-completion-20261119/proof-words/inference-words';
  const parent='lanes/k214-lean/source-completion-20261119/proof-words';
  const read=async path=>{
    if(texts.has(path))return texts.get(path);
    const b=await readFile(resolve(root,path));
    files.push({path,bytes:b.length,sha256:createHash('sha256').update(b).digest('hex')});
    const t=b.toString('utf8');texts.set(path,t);return t;
  };
  const pin=async p=>{await read(p.path);assert.equal(files.find(x=>x.path===p.path).sha256,p.sha256,p.path);};
  await pin({path:'review/champion-source-components-stage5-accepted-20261119.json',
    sha256:'b024161bbad4df7b6b9e378032e9c9813db86515b01b2bff4f6d303385993d4b'});
  await pin({path:'review/k214-proof-words-source-accepted-20261119.json',
    sha256:'6c44b243723ce8a666cea42b6ef96330d4d3fd483fe4d1bed62fb06672b3aeb0'});
  await pin({path:parent+'/handoff.json',sha256:'73195a61479ddb5dc2ba4f0afbf5f1551caaa77f8e9b12dae872c4669e504dae'});
  const predecessor=JSON.parse(await read(parent+'/handoff.json'));
  for(const p of predecessor.files)await pin(p);
  const previousCheck=JSON.parse(await read(parent+'/source-check.json'));
  await pin({path:'review/k214-residual-scheduler-source-accepted-20261119.json',
    sha256:'ede3caf38d2cd6da5ae06be51586312a057e37c80f11f8cc169c1088598e8601'});
  const accepted=JSON.parse(await read('review/k214-residual-scheduler-source-accepted-20261119.json'));
  for(const p of [...accepted.champion_import_order,...accepted.frozen_inputs])await pin(p);
  await pin({path:'lanes/integration/k214-proof-words-independent-review-20261119/handoff-v1.json',
    sha256:'2a9e314c058a04ba54f24ad3eac121f94ea8e607606c91d78e5e831e52482a89'});
  await pin({path:'lanes/integration/k214-proof-words-independent-review-20261119/review-note-v1.txt',
    sha256:'66a61f774ccb988ed341a607c61cc1afe1390842b305a6d24941d82de9ace97a'});
  for(const path of ['lanes/bb196-lean-build/pa196/M6/Source/Cantor.lean',
    'lanes/bb196-lean-build/pa196/M6/Source/AXCode.lean',
    'lanes/bb196-lean-build/pa196/M6/Source/Enumeration.lean',
    'lanes/bb196-lean-build/pa196/PA196/Logic/Basic.lean',
    'lanes/bb196-lean-build/pa196/PA196/Commands/Store.lean',
    'lanes/bb196-lean-build/pa196/PA196/Commands/Words.lean'])await read(path);
  const clean=t=>t.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
  const names=['NativeInferenceWords','InferenceRowWords'],modules=[],declarations=[];
  const expectedImports=[['Champion.K214.Source.NativeWords'],
    ['Champion.K214.Source.NativeInferenceWords','Champion.K214.Source.ResetRowWords']];
  const newTexts={};
  for(const [i,name] of names.entries()) {
    const path=base+'/Champion/K214/Source/'+name+'.lean';
    const raw=await read(path),code=clean(raw);newTexts[name]=code;
    const imports=[...code.matchAll(/^public import ([^\r\n]+)/gm)].map(m=>m[1]);
    assert.deepEqual(imports,expectedImports[i]);
    assert.equal(/\b(sorry|admit|axiom|constant|unsafe|inductive)\b|native_decide|set_option\s+max/.test(code),false,path);
    assert.equal(/PA196\.Commands\.(Words|Compiler)|PA196\.Logic\.Derivation|C222|SourceHaltExtraction|ScheduleProgress|ResidualHaltExtraction/.test(code),false,path);
    modules.push({module:'Champion.K214.Source.'+name,...files.find(x=>x.path===path),imports});
    for(const m of raw.matchAll(/^(def|theorem) (\w+)([\s\S]*?) :=/gm)) {
      const header=m[3];let depth=0,start=-1,groups=[],end=-1;
      for(let j=0;j<header.length;j++) {
        const c=header[j];
        if(c==='('||c==='{'||c==='['){if(depth===0)start=j;depth++;}
        else if(c===')'||c==='}'||c===']'){depth--;if(depth===0)groups.push(header.slice(start+1,j));}
        else if(c===':'&&depth===0){end=j;break;}
      }
      assert.ok(end>=0,m[2]);
      const binders=groups.flatMap(g=>{
        const sep=g.indexOf(':');assert.ok(sep>=0,g);const type=g.slice(sep+1).trim();
        const kind=/^(Nat|PA196\.Commands\.Store|HeadRow|List Enumeration\.Command)$/.test(type)
          ?'data':'source_arithmetic_condition';
        return g.slice(0,sep).trim().split(/\s+/).map(name=>({name,type,kind}));
      });
      declarations.push({kind:m[1],name:'K214.Source.ProofWords.'+m[2],path,
        line:raw.slice(0,m.index).split('\n').length,statement:m[1]+' '+m[2]+m[3],binders});
    }
  }
  const inventory=[...accepted.champion_import_order,...previousCheck.modules,...modules];
  const byModule=new Map(inventory.map(p=>[p.module,p]));
  const reached=new Set(),frontier=new Set(),closure=[];
  const visit=async name=>{
    if(!name.startsWith('Champion.')){frontier.add(name);return;}
    if(reached.has(name))return;reached.add(name);
    const p=byModule.get(name);assert.ok(p,'unresolved Champion import '+name);
    await pin(p);const code=clean(await read(p.path));
    assert.equal(/\b(sorry|admit|axiom|constant|unsafe)\s|native_decide/.test(code),false,p.path);
    for(const m of code.matchAll(/^(?:public )?import ([^\r\n]+)/gm))await visit(m[1]);
    closure.push(p);
  };
  await visit('Champion.K214.Source.InferenceRowWords');
  assert.equal(closure.length,52);
  const markers={
    NativeInferenceWords:['4 * pair (rho8 d 0 h d) 0 = 4 * pair h d + 2',
      '(push_total a w d h) (offset_total i (pair a w))','universal_ge_two d h',
      '.halted (mpRemainder b) ⟨1,pair (wim 1 b) w,0,0⟩','ax_shift10 b 0 0 b 0 w b 0',
      '.halted (mpRemainder b ++ tail) ⟨a,pair (wim a b) w,0,0⟩',
      'else executeWord tail ⟨b,w,0,0⟩','exact mpSuffix_append_result a b w tail'],
    InferenceRowWords:['select_head6 i b a t w','(push_total q w 0 0)',
      '(generalizedHeadWord_total row D H A i 0 (pair q w))',
      '(push_total (wal i a) (pair q w) 0 0)','universal_ge_two i a',
      '(mpSuffix_normal (wal i a) (head6Consequent i a b) w ha)',
      '(resetStore s).w,0,0','Enumeration.word_candidate','candidate_normal_steps']
  };
  for(const [name,list] of Object.entries(markers))for(const marker of list)
    assert.ok(newTexts[name].includes(marker),name+': '+marker);
  const audit=clean(await read(base+'/InferenceWordsAudit.lean'));
  const theorems=declarations.filter(x=>x.kind==='theorem');
  const probes=[...audit.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
  assert.deepEqual(probes,theorems.map(x=>x.name));assert.equal(theorems.length,17);
  const conditions=theorems.flatMap(d=>d.binders.filter(b=>b.kind!=='data').map(b=>({theorem:d.name,...b})));
  assert.deepEqual(conditions.map(x=>[x.theorem.split('.').at(-1),x.name,x.type]),
    [['command_shift_halt','hs','t+h=1'],['mpSuffix_normal','ha','a ≠ 1']]);
  await read(base+'/source-proof.txt');
  const list=async dir=>{
    const out=[];for(const e of await readdir(resolve(root,dir),{withFileTypes:true})) {
      if(e.isDirectory())out.push(...await list(dir+'/'+e.name));
      else {const b=await readFile(resolve(root,dir,e.name));
        out.push({path:dir+'/'+e.name,bytes:b.length,lexicalTokens:(b.toString('utf8').match(/\S+/g)||[]).length});}
    }return out;
  };
  const artifacts=await list(base);assert.ok(artifacts.reduce((n,x)=>n+x.bytes,0)<3*1024*1024);
  assert.ok(artifacts.every(x=>x.lexicalTokens<50000));
  assert.ok((performance.now()-started)/1000<25);
  const counts={};for(const d of theorems)for(const b of d.binders)counts[b.kind]=(counts[b.kind]||0)+1;
  return {status:'STATIC_SOURCE_IDENTITIES_PASS_PENDING_INDEPENDENT_REVIEW_AND_LEAN',
    elapsedSeconds:(performance.now()-started)/1000,files,modules,declarations,theoremBinderCounts:counts,
    conditions,championImportClosure:closure,externalFrontier:[...frontier].sort(),
    acceptedAndPinnedInventory:inventory,unreachedInventory:inventory.filter(x=>!reached.has(x.module)),
    futureAxiomProbes:probes,newTheorems:17,artifacts,
    priorReview:'CONVENTIONAL_SOURCE_PASS_PENDING_LEAN_EXCLUDES_THIS_NEW_PACKET',
    builds:0,replays:0,sourceExecution:0,remoteRequests:0,serializedTraceTerms:0,
    leanStatus:'UNCOMPILED_AXIOMS_UNOBSERVED',cloudStatus:'UNOBSERVED_NO_REQUESTS',
    UNREGISTERED_SORRIES:{count:0,scope:'actual Champion closure textual scan'},
    DRAFT_IMPORT_VIOLATIONS:{count:0,scope:'actual Champion import traversal'},SEALED_THIS_TURN:[]};
}
