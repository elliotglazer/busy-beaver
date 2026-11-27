import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {compile} from '../q218-baseline-20261127/q_ram_stack_compiler.mjs';
import {headerMachine} from '../efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../efa1988-20261127/backend/stored.mjs';
const here=path.dirname(fileURLToPath(import.meta.url)),base=path.dirname(here),src=path.join(base,'q218-baseline-20261127');
const read=f=>fs.readFileSync(path.join(src,f));
const hash=b=>createHash('sha256').update(b).digest('hex');
const pins={
'q_verifier_ram.json':'28b437ca2a9a332139f7924564ebcda86b57786ba1725da0686979dd4da8dea8',
'q_verifier_vm.json':'617dc657237ebaaa2368e2c8b06765ee397d62736acb000c18f5d765e7440940',
'q_ordinary_search.tm':'7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590',
'q_ordinary_search.actions.json':'b344ba2e3a7cb886e2373dd83ea0143434106b51a8a498563cf82cc8bddd94d2'};
for(const [f,h] of Object.entries(pins))assert.equal(hash(read(f)),h,f);
const spec=JSON.parse(read('q_verifier_ram.json')),vm=compile(spec);
assert.equal(hash(JSON.stringify(vm)+'\n'),pins['q_verifier_vm.json'],'RAM to VM exact bytes');
assert.deepEqual(vm,JSON.parse(read('q_verifier_vm.json')));
const h=headerMachine(vm,'group','decode'),cold=blockLoader(h.table,vm.initial,14);
const actions=JSON.parse(read('q_ordinary_search.actions.json'));
assert.deepEqual(Array.from(cold.table),actions,'raw header plus loader exact actions');
assert.equal(actions.length,2*105611);
const lines=read('q_ordinary_search.tm').toString('utf8').trimEnd().split('\n');
assert.equal(lines.length,actions.length);
let haltTransitions=0;
for(let i=0;i<lines.length;i++){
 const f=lines[i].split(' ');assert.equal(f.length,5);
 const [q,r,w,dir,d]=[Number(f[0]),Number(f[1]),Number(f[2]),f[3],Number(f[4])];
 assert.equal(q,i>>1);assert.equal(r,i&1);assert.ok(w===0||w===1);
 assert.ok(dir==='L'||dir==='R');assert.ok(Number.isInteger(d)&&d>=0&&d<=105611);
 assert.equal(4*d+(dir==='R'?2:0)+w,actions[i]);
 if(d===105611)haltTransitions++;
}
assert.ok(haltTransitions>0);
const entries=JSON.parse(read('q_ordinary_search.entries.json'));
assert.deepEqual(entries,{bodyOffset:cold.offset,entry:h.entry,addresses:h.addresses,width:h.width});
assert.equal(h.width,15);assert.equal(cold.offset,90);
assert.equal(h.addresses.indexOf(vm.trampolinePop),2471);
assert.equal(cold.offset+h.entry[vm.phase],20818);
let state=0,head=0;const ones=new Set();let earlyCanonical=0;
const expected=new Set(Array.from({length:39},(_,i)=>-615+i));
for(let i=0;i<280;i++)expected.add(-559+2*i+1);
for(let j=0;j<15;j++)if((2471>>j)&1)expected.add(-562-j);
function isCanonical(){return state===20818&&head===-561&&ones.size===expected.size&&[...ones].every(x=>expected.has(x));}
for(let step=0;step<8683;step++){
 if(isCanonical())earlyCanonical++;
 assert.ok(state<105611,'initializer cannot halt');
 const a=actions[2*state+Number(ones.has(head))];
 if(a&1)ones.add(head);else ones.delete(head);head+=(a&2)?1:-1;state=a>>>2;
}
assert.equal(earlyCanonical,0);assert.ok(isCanonical(),'entire initialized tape matches fixed metadata');
const receipt={status:'PASS',scope:'exact artifact reconstruction and literal blank initialization; no semantic or universal phase conclusion from finite replay alone',
 pins,states:105611,transitions:lines.length,haltTransitions,vmInstructions:vm.program.length,stacks:vm.stacks,
 loadedZero:{steps:8683,state,head,ones:ones.size,earlyCanonical},exactReconstruction:['RAM to VM bytes','raw group/decode header plus width14 blockLoader actions','every textual transition','entry/address metadata']};
console.log(JSON.stringify(receipt,null,2));
if(process.argv.includes('--save'))fs.writeFileSync(path.join(here,'q-table-independent-checks.json'),JSON.stringify(receipt,null,2)+'\n',{flag:'wx'});
