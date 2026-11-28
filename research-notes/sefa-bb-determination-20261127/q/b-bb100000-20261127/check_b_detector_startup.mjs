import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from '../efa-large-20261127/efa1887/bytecode.mjs';
const U=n=>new URL(n,import.meta.url),read=n=>readFileSync(U(n));
const meta=JSON.parse(read('b_bound_detector.json')),spec=JSON.parse(read('b_detector_horn.json'));
const text=read('b_bound_detector.tm'),packed=JSON.parse(read('b_bound_detector.actions.json'));
if(createHash('sha256').update(text).digest('hex')!=='da745765442d7bf4eef1aff967b7df094c6705f10fb8aeb38d0d049c91e5902b')throw Error('bad table');
const lines=text.toString().trimEnd().split('\n');
if(lines.length!==2*meta.states||packed.length!==lines.length)throw Error('row count');
for(let i=0;i<lines.length;i++){const [q,b,w,d,t]=lines[i].split(' ');
 if(+q!==(i>>1)||+b!==(i&1)||!['0','1'].includes(w)||!['L','R'].includes(d)||+t<0||+t>meta.halt||4*Number(t)+2*Number(d==='R')+Number(w)!==packed[i])throw Error('row mismatch');}
const vm=build(spec,6,{pooled:true,unary:true,keepPool:false,deferCursor:false,goalRecord:true,flip:0});
const initial=[...vm.initial,1],st=new Int32Array(packed);
const tape=new Uint8Array(300000),base=200000;
let n=0,pos=0,q=0,low=0,hi=0;
function tick(){const at=pos+base;if(at<0||at>=tape.length||q===meta.halt)throw Error('escape or halt');
 const a=st[2*q+tape[at]];tape[at]=a&1;pos+=(a&2)?1:-1;q=a>>>2;n++;}
for(let i=0;i<meta.loaderSteps;i++)tick();
const home=pos,body=meta.literalLoaderStates;
if(q!==body)throw Error('body start');
const mask=new Set();
for(let x=-base;x<home-meta.headerWidth-2;x++)if(tape[base+x])mask.add(x);
const expected=new Set(mask);
for(let j=0;j<meta.headerWidth;j++)if(meta.returnAddress>>j&1)expected.add(home-3-j);
for(let j=0;j<initial.length;j++){
 if(initial[j]&2)expected.add(home+2*j);
 if(initial[j]&1)expected.add(home+2*j+1);
}
while(q!==meta.phaseControl){if(n>meta.loaderSteps+10000000)throw Error('trampoline limit');tick();}
if(pos!==home-2)throw Error('phase head');
for(let j=0;j<tape.length;j++)if(Boolean(tape[j])!==expected.has(j-base))throw Error('full canonical tape '+(j-base));
console.log(JSON.stringify({status:'PASS',allPrintedRows:lines.length,workingStates:meta.states,
 loaderSteps:meta.loaderSteps,fullInitializer:n,home,phaseHead:pos,phaseControl:q,
 immutableOnes:mask.size,allOneCells:expected.size,headerWidth:meta.headerWidth,returnAddress:meta.returnAddress,
 sourceRomBits:vm.romBits.length,entireWindowVerified:tape.length,scope:'Machine/loader identity and literal loaded-zero geometry, without a positive B-bound proof.'}));
