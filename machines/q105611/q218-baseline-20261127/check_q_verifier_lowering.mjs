import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {compile,runVm} from './q_ram_stack_compiler.mjs';
import {runRam} from './q_ram_interpreter.mjs';
const spec=JSON.parse(readFileSync(new URL('q_verifier_ram.json',import.meta.url)));
const tests=JSON.parse(readFileSync(new URL('q_ram_fixtures.json',import.meta.url)));
const prefix=structuredClone(spec),main=prefix.functions.find(f=>f.name==='main');
const pos=main.code.findLastIndex(r=>r[0]==='eq'&&r[1]==='main.root'&&r[2]==='$c'+spec.falseId);
if(pos<0)throw Error('missing final false check');
main.code[pos]=['jmp',main.code[pos][3]];
let count=0,maxRamSteps=0;
for(const t of tests){
 const p=BigInt('0x'+t.hex),a=runRam(prefix,p),b=runRam(spec,p);
 if(a.accepted!==t.valid||b.accepted)throw Error('RAM disagreement fixture '+count+' '+JSON.stringify({expected:t.valid,actual:a.accepted,steps:a.steps,fn:a.fn}));
 count++;maxRamSteps=Math.max(maxRamSteps,a.steps);
}
const vm=compile(spec),vmp=compile(prefix),small=JSON.parse(readFileSync(new URL('q_vm_small_fixtures.json',import.meta.url)));
let vmChecks=0,maxVmSteps=0;
for(const t of small){
 const p=BigInt('0x'+t.hex),r=runVm(vmp,p,{limit:2000000000});
 if(r.accepted!==t.valid)throw Error('stack VM disagreement '+vmChecks+' at '+r.q);
 maxVmSteps=Math.max(maxVmSteps,r.steps);vmChecks++;console.log(JSON.stringify({vmRule:t.rule,steps:r.steps}));
}
for(let p=0n;p<32n;p++){
 const a=runVm(vm,p,{limit:2000000}),b=runRam(spec,p);
 if(a.accepted!==b.accepted)throw Error('malformed VM disagreement');
 vmChecks++;maxVmSteps=Math.max(maxVmSteps,a.steps);
}
writeFileSync(new URL('q_verifier_vm.json',import.meta.url),JSON.stringify(vm)+'\n');
const receipt={status:'PASS',ramChecks:count,positivePrefixGuardOnlyChangedAt:pos,vmChecks,maxRamSteps,maxVmSteps,
 instructions:vm.program.length,stacks:vm.stacks,registers:spec.registers.length,arrays:spec.arrays.length,
 vmSha256:createHash('sha256').update(readFileSync(new URL('q_verifier_vm.json',import.meta.url))).digest('hex')};
writeFileSync(new URL('q-verifier-lowering-checks.json',import.meta.url),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
