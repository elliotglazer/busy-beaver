import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {headerMachine} from '../efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../efa1988-20261127/backend/stored.mjs';
import {checkBinary,checkLoader} from '../efa1988-20261127/backend/check-core.mjs';
const dir=new URL('.',import.meta.url),vm=JSON.parse(readFileSync(new URL('q_verifier_vm.json',dir)));
const hash=x=>createHash('sha256').update(x).digest('hex');
const h=headerMachine(vm,'group','decode'),cold=blockLoader(h.table,vm.initial,14);
const loader=checkLoader(cold,vm),binaryCases=checkBinary(h.wide,h.binary);
const target=cold.offset+h.entry[vm.phase],H=loader.head,ones=new Set();
let q=0,p=0,steps=0;
while(q!==target||p!==H-2){
 if(++steps>10000000)throw Error('initializer failed to reach canonical loaded zero');
 const a=cold.table[2*q+Number(ones.has(p))];
 if(a&1)ones.add(p);else ones.delete(p);p+=(a&2)?1:-1;q=a>>>2;
 if(q>=cold.table.length/2)throw Error('initializer halted');
}
const address=h.addresses.indexOf(vm.trampolinePop);
const debris=[...ones].filter(x=>x<H-h.width-2).sort((a,b)=>a-b);
const expected=new Set(debris);
for(let i=0;i<vm.initial.length;i++){const s=vm.initial[i];if(s>>1)expected.add(H+2*i);if(s&1)expected.add(H+2*i+1);}
for(let j=0;j<h.width;j++)if((address>>j)&1)expected.add(H-3-j);
if(ones.size!==expected.size||[...ones].some(x=>!expected.has(x)))throw Error('canonical zero tape mismatch');
const packed=JSON.stringify(Array.from(cold.table))+'\n';
writeFileSync(new URL('q_ordinary_search.actions.json',dir),packed);
const table=Array.from(cold.table,(a,i)=>[i>>1,i&1,a&1,(a&2)?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
writeFileSync(new URL('q_ordinary_search.tm',dir),table);
const metadata={format:'Q ordinary G_gamma deterministic binary blank enumerator',
 workingStates:cold.table.length/2,halt:cold.table.length/2,start:0,alphabet:[0,1],
 tableSha256:hash(table),actionsSha256:hash(packed),vmSha256:hash(readFileSync(new URL('q_verifier_vm.json',dir))),
 ramSha256:hash(readFileSync(new URL('q_verifier_ram.json',dir))),vmInstructions:vm.program.length,stacks:vm.stacks,
 loader:{...loader,bodyOffset:cold.offset},binaryCoreCases:binaryCases,
 canonical:{home:H,head:H-2,control:target,candidateStack:vm.candidate,
 candidateEncoding:'minimal binary LSB first; empty means zero',
 phaseVmInstruction:vm.phase,trampolineVmInstruction:vm.trampoline,trampolinePopVmInstruction:vm.trampolinePop,
 headerWidth:h.width,previousAddress:address,leftDebris:debris,loadedZeroInitializerSteps:steps,
 virginBlankIsSeparate:true,allOtherStacksEmpty:true},
 rawBodyStates:h.table.length/2,headerCounts:h.counts,
 phaseBound:{n:'candidate bit length, zero has length0',M:'1000*(n+100)^2',U:'10000000000*(n+100)^6',
 P:'100*(U+1)*(M+stacks+headerWidth+10)+loadedZeroInitializerSteps',
 status:'paper source bound pending independent review'}};
writeFileSync(new URL('q_ordinary_search.metadata.json',dir),JSON.stringify(metadata,null,2)+'\n');
writeFileSync(new URL('q_ordinary_search.entries.json',dir),JSON.stringify({bodyOffset:cold.offset,entry:h.entry,addresses:h.addresses,width:h.width})+'\n');
console.log(JSON.stringify(metadata));
