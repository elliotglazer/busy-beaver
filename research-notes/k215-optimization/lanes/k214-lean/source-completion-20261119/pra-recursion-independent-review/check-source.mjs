import { readFile } from 'node:fs/promises';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import assert from 'node:assert/strict';

// Independent source identity, binder and import audit. No proof interpretation.
export async function check(root) {
  const started=performance.now();const pins=[];const texts=new Map();
  const read=async name=>{
    if(texts.has(name))return texts.get(name);
    const bytes=await readFile(resolve(root,name));
    pins.push({path:name,bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')});
    const t=bytes.toString('utf8');texts.set(name,t);return t;
  };
  const base='lanes/pra-lean/source-completion-20261119/positive-instance/function-term/recursion/';
  const handoff=JSON.parse(await read(base+'handoff.json'));
  assert.equal(pins.at(-1).sha256,'f2505f094a1e47e3b9de7824c2f43f9d2345e5cf13c171b7a65f9521eb81bd83');
  for(const [p,h] of Object.entries(handoff.files)) {
    await read(base+p);assert.equal(pins.find(x=>x.path===base+p).sha256,h,p);
  }
  const inputPins=JSON.parse(texts.get(base+'input-pins.json'));
  for(const [p,h] of Object.entries(inputPins)) {
    await read(p);assert.equal(pins.find(x=>x.path===p).sha256,h,p);
  }
  const manifest=JSON.parse(texts.get('targets/champions-manifest.json'));
  for(const p of [...manifest.anchors,...manifest.definitions]) {
    await read(p.path);assert.equal(pins.find(x=>x.path===p.path).sha256,p.full_file_sha256||p.sha256,p.path);
  }
  const receiptPath='lanes/champion-lean-build/first-lemmas2-results.json';
  const oldReceipt=JSON.parse(await read(receiptPath));
  assert.equal(pins.at(-1).sha256,'f0a8b404e47351b23593cec81960811626f6e037b988adc58a28debbb52531be');
  const ri=oldReceipt.find(x=>x.name==='Champion/PRA243/Proof/RightIdentity.lean');
  assert.equal(ri.pass,true);
  assert.equal(ri.sha256,'ee75246c48b80e0497d57e0baecc332eb1f2b2e6e141009f9bd0a4592a0f056f');
  const audit=oldReceipt.find(x=>x.name==='FirstLemmasAudit.lean');
  assert.equal(audit.pass,true);
  assert.ok(audit.log.includes("'PRA243.Proof.rightIdentity' does not depend on any axioms"));
  const newPaths=['RecursionEquations','ParameterFreeRecursion'].map(n=>base+'Champion/PRA243/Proof/EquationCompiler/'+n+'.lean');
  const clean=t=>t.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
  const rows=[];const declarations=[];const closure=[];
  const banned=new Set(manifest.anchors.flatMap(x=>[x.module,x.provider_module]));
  for(const p of newPaths) {
    const code=clean(texts.get(p));
    assert.equal(/\b(sorry|admit|axiom|unsafe)\b|native_decide|set_option\s+max|^variable\b/m.test(code),false,p);
    assert.ok(code.trimStart().startsWith('module'));
    const defs=[...code.matchAll(/^def (\w+)([^]*?)(?=^def |^end )/gm)];
    for(const d of defs) {
      // The declaration header can contain ':' inside a group; use the full
      // prefix before ':=' and parse its leading input groups independently.
      const full=d[2].split(':=')[0];let k=0;const actual=[];
      while(k<full.length) {
        while(/\s/.test(full[k]||'')&&k<full.length)k++;
        if(full[k]!=='(')break;
        let dep=0,j=k;
        do {if(full[j]==='(')dep++;if(full[j]===')')dep--;j++;}while(dep&&j<full.length);
        const g=full.slice(k+1,j-1);const colon=g.indexOf(':');assert.ok(colon>0);
        const typ=g.slice(colon+1).trim();
        assert.ok(typ==='Nat'||/^StandardPRA\.Function(?:\s|$)/.test(typ),d[1]+': '+typ);
        for(const name of g.slice(0,colon).trim().split(/\s+/))actual.push({declaration:d[1],binder:name,type:typ,classification:'SOURCE_DATA'});
        k=j;
      }
      declarations.push({path:p,name:d[1],inputs:actual});rows.push(...actual);
    }
  }
  assert.equal(declarations.length,22);assert.equal(rows.length,37);
  const producer=JSON.parse(texts.get(base+'binder-audit.json'));
  assert.deepEqual(rows.map(({declaration,binder,type})=>({declaration,binder,type})),
    producer.rows.map(({declaration,binder,type})=>({declaration,binder,type})));
  const maps=new Map([
    ['Champion.PRA243.Proof.EquationCompiler.RecursionEquations',newPaths[0]],
    ['Champion.PRA243.Proof.EquationCompiler.ParameterFreeRecursion',newPaths[1]],
    ['Champion.PRA243.Proof.EquationCompiler.FunctionCodes','lanes/pra-lean/source-completion-20261119/positive-instance/function-term/Champion/PRA243/Proof/EquationCompiler/FunctionCodes.lean'],
    ['Champion.PRA243.Proof.EquationCompiler.PackedTuples','lanes/pra-lean/source-completion-20261119/positive-instance/Champion/PRA243/Proof/EquationCompiler/PackedTuples.lean'],
    ['Champion.PRA243.Proof.EquationCompiler.HornEquality','lanes/pra-lean/source-completion-20261119/positive-instance/Champion/PRA243/Proof/EquationCompiler/HornEquality.lean'],
    ['Champion.PRA243.Proof.RightIdentity','lanes/champion-lean-build/project/Champion/PRA243/Proof/RightIdentity.lean'],
    ['Champion.PRA243.Meaning','lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean']]);
  for(const [module,p] of maps) {
    const code=clean(await read(p));const deps=[...code.matchAll(/^(?:public )?import ([^\r\n]+)/gm)].map(x=>x[1]);
    assert.ok(deps.every(x=>!banned.has(x)));
    assert.ok(deps.every(x=>maps.has(x)||x==='M6.Zip'));
    closure.push({module,path:p,sha256:pins.find(x=>x.path===p).sha256,imports:deps});
  }
  const rec=clean(texts.get(newPaths[0]));const zero=clean(texts.get(newPaths[1]));
  assert.equal((rec.match(/Derivation\.iterUnique/g)||[]).length,4);
  assert.equal((zero.match(/PRA243\.Proof\.rightIdentity/g)||[]).length,1);
  assert.ok(zero.includes('PRA243.Proof.rightIdentity succ'));
  assert.ok(zero.includes('(nullaryConstancy g zero)'));
  assert.ok(zero.includes('noParameterRecursionBase g (functionCode h)'));
  assert.ok(zero.includes('noParameterRecursionStep (functionCode g) (functionCode h)'));
  return {status:'INDEPENDENT_SOURCE_IDENTITIES_PASS_NOT_KERNEL',elapsedSeconds:(performance.now()-started)/1000,
    pins,declarations,binderRows:rows,championClosure:closure,
    definitions:22,dataBinders:37,logicalInputPremises:0,iterUniqueApplications:4,rightIdentityUses:1,
    frozenAnchorsMatched:8,frozenMeaningsMatched:3,
    previousCompiledDependency:{path:'lanes/champion-lean-build/project/'+ri.name,sha256:ri.sha256,
      receipt:receiptPath,pass:true,axiomsAsReported:'none',scope:'RightIdentity only; read existing receipt'},
    leanStatus:'NEW_MODULES_UNCOMPILED_AXIOMS_UNOBSERVED',cloudStatus:'UNOBSERVED_NO_REQUESTS',
    builds:0,replays:0,numericEvaluation:0,remoteRequests:0,producerEdits:0,serializedTraceTerms:0};
}
