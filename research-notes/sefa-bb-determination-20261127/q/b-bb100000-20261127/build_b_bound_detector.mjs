import {readFileSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from '../efa-large-20261127/efa1887/bytecode.mjs';
import {headerMachine} from '../q105611-b-sh-20261127/efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../q105611-b-sh-20261127/efa1988-20261127/backend/stored.mjs';
const url=n=>new URL(n,import.meta.url),hash=x=>createHash('sha256').update(x).digest('hex');
const source=readFileSync(url('b_detector_horn.json')),spec=JSON.parse(source);
const vm=build(spec,6,{pooled:true,unary:true,keepPool:false,deferCursor:false,goalRecord:true,flip:0});
const oldEntry=vm.setup, scratch=vm.stacks, trampoline=vm.program.length,last=trampoline+1;
const body=vm.program.map(r=>{
 const j=r[0]==='push'?3:2;
 return [...r.slice(0,j),...r.slice(j).map(t=>t===oldEntry?trampoline:t)];
});
body.push(['push',scratch,0,last],['pop',scratch,oldEntry,oldEntry,oldEntry]);
const vm2={program:body,stacks:vm.stacks+1,start:trampoline};
const h=headerMachine(vm2,'group','decode');
const loader=blockLoader(h.table,[...vm.initial,1],12),tt=loader.table,n=tt.length/2;
if(n>100000)throw Error('detector state bound '+n);
const rows=[];
for(let i=0;i<tt.length;i++){const a=tt[i];if(a<0 || (a>>>2)>n)throw Error('malformed action');
 rows.push([i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' '));}
function save(f,b){const p=url(f),r=Buffer.from(b);if(existsSync(p)){
 if(!readFileSync(p).equals(r))throw Error('existing output differs: '+f);
 }else writeFileSync(p,r,{flag:'wx'});return hash(r);}
const tableSha=save('b_bound_detector.tm',rows.join('\n')+'\n');
const actionsSha=save('b_bound_detector.actions.json',JSON.stringify(Array.from(tt))+'\n');
const vmSha=save('b_bound_detector.vm.json',JSON.stringify(vm2)+'\n');
const res={states:n,rows:tt.length,workingStart:0,halt:n,goal:'authenticated B proof of conventional <=100000-state explicit FH upper bound with a unary numeral',
 rules:spec.rules.length,program:body.length,stacks:vm2.stacks,rawHeaderStates:h.table.length/2,romBits:vm.romBits.length,
 literalLoaderStates:loader.offset,loaderWidth:12,loaderSteps:loader.steps,phaseVM:oldEntry,
 phaseControl:h.entry[oldEntry]+loader.offset,returnAddress:h.addresses.indexOf(last),headerWidth:h.width,
 sourceSha:hash(source),vmSha,tableSha,actionsSha};
save('b_bound_detector.json',JSON.stringify(res,null,2)+'\n');console.log(JSON.stringify(res));
