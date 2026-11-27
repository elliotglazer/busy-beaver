import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {makeRomProgram} from './stored.mjs';
import {runFixture} from './check-core.mjs';
const dest=n=>fileURLToPath(new URL(n,import.meta.url));
const spec=JSON.parse(readFileSync(dest('spec.json'))), vm=makeRomProgram(spec);
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function decode(record,rule){
 const src=record.split('').map(Number);let pc=0;
 const bit=()=>{if(pc>=src.length)throw Error('short record');return src[pc++]};
 const idx=()=>4*bit()+2*bit()+bit();
 const vars=[...new Set([rule.head,...rule.premises].flat().filter(v=>typeof v==='string'))];
 let preload=[], chunks=[], which=[],seq=[];
 while(pc<src.length){
   if(!bit()){seq.push(bit());continue}
   if(!bit()){
     const isParse=bit(),i=idx();
     if(i>=vars.length)throw Error('variable out of range');
     if(isParse){if(seq.length||chunks.length)throw Error('late parse');preload.push(i)}
     else seq.push(vars[i]);
     continue;
   }
   if(!bit()){which.push('head');chunks.push(seq.reverse());seq=[];continue}
   if(!bit()){which.push('premise');chunks.push(seq.reverse());seq=[];continue}
   if(pc!==src.length||seq.length)throw Error('early end');break;
 }
 if(!same(preload,vars.map((_,i)=>i))||!same(chunks,[rule.head,...[...rule.premises].reverse()])||
    !same(which,['head',...rule.premises.map(()=>'premise')]))throw Error('wrong encoded clause '+rule.name);
}
for(let i=0;i<spec.rules.length;i++)decode(vm.records[i],spec.rules[i]);
let mutated=vm.records[0].split('');
mutated[1]=mutated[1]==='0'?'1':'0';let caught=false;
try{decode(mutated.join(''),spec.rules[0])}catch{caught=true}if(!caught)throw Error('ROM mutation accepted');
const fs=JSON.parse(readFileSync(dest('fixtures.json')));
const result=[];
for(const x of fs){
 const finite=100000000;
 const [ok,steps]=runFixture(vm,x.goal,x.script,finite);if(!ok)throw Error(x.name+' rejected');
 const [wrong]=runFixture(vm,spec.goal,x.script,finite);if(wrong)throw Error(x.name+' proved falsity');
 const [short]=runFixture(vm,x.goal,x.script.slice(0,-1),finite);if(short)throw Error(x.name+' accepted truncation');
 result.push({name:x.name,nodes:x.nodes,steps,bits:x.script.length,wrongGoalRejected:!wrong,truncatedRejected:!short});
}
const report={decodedRecords:spec.rules.length,changedRecordRejected:caught,fixtures:result};
writeFileSync(dest('semantic-checks.json'),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify(report));
