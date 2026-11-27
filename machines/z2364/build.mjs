import { readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { auditRecords, checkToy, checkRectangles } from './independent.mjs';
import { createHash } from 'node:crypto';
import { gzipSync, gunzipSync } from 'node:zlib';
import { zRules } from './rules.mjs';
import { makeProgram } from './program.mjs';
import { wideMachine, binaryMachine, compress } from './table.mjs';
import { makeRomProgram, prefixLoader, blockLoader, reorder, frequencyOrder } from './stored.mjs';
import { semanticFixtures, runFixture, checkLogical, checkBinary, checkQuotient, checkLoader } from './verify.mjs';

const folder=path.dirname(fileURLToPath(import.meta.url));
const dest=name=>path.join(folder,name);
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
function packed(table) {
  const data=Buffer.alloc(table.length*4);
  for(let i=0;i<table.length;i++)data.writeUInt32LE(table[i],4*i);
  return data;
}
const spec=zRules(), direct=makeProgram(spec), baseWide=wideMachine(direct),baseBin=binaryMachine(baseWide,false);
const baselineChecks={stackInstructions:checkLogical(direct,baseWide),binaryMacros:checkBinary(baseWide,baseBin)};
const baseline=packed(baseBin.table),archive=gzipSync(baseline,{level:9});
writeFileSync(dest('z-baseline.tm32.gz'),archive);
if(!gunzipSync(readFileSync(dest('z-baseline.tm32.gz'))).equals(baseline))throw Error('baseline roundtrip');
const intermediate=[];
for(const flags of [[false,false],[true,false],[true,true]]){
  const vm=makeRomProgram(spec,...flags),wide=wideMachine(vm),body=compress(binaryMachine(wide,true).table);
  intermediate.push({typed:flags[0],packed:flags[1],romBits:vm.romBits.length,imageBits:vm.image.length,
    linearLoaderStates:prefixLoader(body.table,vm.initial).length/2});
}
const reference=makeRomProgram(spec),order=frequencyOrder(reference),vm=reorder(reference,order);
const wide=wideMachine(vm),binary=binaryMachine(wide,true),compressed=compress(binary.table);
const variants=[];
for(let width=2;width<=64;width++) {
  const init=blockLoader(compressed.table,vm.initial,width);
  variants.push({width,states:init.table.length/2,loader:init.offset});
}
variants.sort((a,b)=>a.states-b.states||a.width-b.width);
const machine=blockLoader(compressed.table,vm.initial,variants[0].width);
const m=machine.table.length/2;
const checks={logicalMacroCases:checkLogical(vm,wide),binaryMacroCases:checkBinary(wide,binary),
  quotientStates:checkQuotient(binary.table,compressed),startup:checkLoader(machine,vm)};
const fixture=semanticFixtures(spec,reference);
function expectRejected(f, message) {
  try { f(); } catch (error) { if(error.message.includes(message)) return; throw error; }
  throw Error('corrupted data passed the checker');
}
const badMacro={...binary,table:binary.table.slice()};
badMacro.table[0]^=1;
expectRejected(()=>checkBinary(wide,badMacro),'binary macro mismatch');
const badQuotient={...compressed,table:compressed.table.slice()};
badQuotient.table[0]^=1;
expectRejected(()=>checkQuotient(binary.table,badQuotient),'quotient row mismatch');
checks.corruptedRowsRejected=2;
checks.ruleImage=auditRecords(spec,reference);
checks.syntheticBlank=checkToy(makeRomProgram,reorder,frequencyOrder,wideMachine,binaryMachine,compress,blockLoader);
checks.flatHistoryFixtures=checkRectangles();
checks.positiveFixtureSteps=fixture.positive.map(p=>{
  const [ok,steps]=runFixture(reference,p.head,p.bits);
  if(!ok||runFixture(reference,spec.goal,p.bits)[0]||runFixture(reference,p.head,p.bits.slice(0,-1))[0])
    throw Error('proof fixture mismatch');
  return steps;
});
const text=Array.from(machine.table,(a,i)=>[i>>1,i%2,a%2,(a&2)?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const filename='z'+m+'.tm';writeFileSync(dest(filename),text);
const reload=readFileSync(dest(filename),'utf8').trimEnd().split('\n');
for(const [i,line]of reload.entries()){
  const [q,b,w,d,t]=line.split(' ');if(+q!==(i>>1)||+b!==i%2||+t>m||!['L','R'].includes(d)||
    4*Number(t)+(d==='R'?2:0)+Number(w)!==machine.table[i])throw Error('literal row roundtrip');
}
const result={theory:'Zermelo set theory with Foundation, full Separation, no Choice and no Replacement',
  proofBase:'PRA',ruleCount:spec.rules.length,baseline:{states:baseBin.table.length/2,stackProgram:direct.program.length,
    wideStates:baseWide.states.length,rawLittleEndianSHA256:digest(baseline),gzipSHA256:digest(archive),checks:baselineChecks},
  intermediate,workingStates:m,filename,sha256:digest(text),initial:0,halt:m,rows:reload.length,
  stackOrder:order,storedProgram:vm.program.length,syntaxImageBits:vm.romBits.length,fourSymbolStates:wide.states.length,
  binaryBodyBeforeSharing:binary.table.length/2,body:compressed.table.length/2,loaderStates:machine.offset,
  loaderWidth:machine.width,blocks:machine.blocks,initialZeroPadding:machine.pad,checks,variants};
writeFileSync(dest('receipt.json'),JSON.stringify(result,null,2)+'\n');
writeFileSync(dest('rules.json'),JSON.stringify(spec,null,2)+'\n');
console.log(JSON.stringify({baseline:result.baseline.states,states:m,sha256:result.sha256,checks}));
