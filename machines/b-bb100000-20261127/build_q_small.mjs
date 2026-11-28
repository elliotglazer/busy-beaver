import {readFileSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {headerMachine} from '../q105611-b-sh-20261127/efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../q105611-b-sh-20261127/efa1988-20261127/backend/stored.mjs';
import {compress} from '../q105611-b-sh-20261127/efa1988-20261127/backend/table.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url));
const hash=b=>createHash('sha256').update(b).digest('hex');
function save(n,body){
  const dest=new URL(n,import.meta.url),raw=Buffer.from(body);
  if(existsSync(dest)){
    if(!raw.equals(readFileSync(dest)))throw Error('existing output differs: '+n);
  }else writeFileSync(dest,raw,{flag:'wx'});
  return hash(raw);
}
const vm=JSON.parse(read('q_reduced_vm.json'));
const oldBytes=read('../q105611-b-sh-20261127/q218-baseline-20261127/q_verifier_vm.json');
if(hash(oldBytes)!=='617dc657237ebaaa2368e2c8b06765ee397d62736acb000c18f5d765e7440940')throw Error('old VM identity');
const old=JSON.parse(oldBytes),map=JSON.parse(read('q_vm_quotient_map.json'));
function num(x){if(x==='HALT')return x;if(map[x]<0)throw Error('unmapped reachable destination');return map[x];}
for(let i=0;i<old.program.length;i++)if(map[i]>=0){
  const source=old.program[i],cut=source[0]==='push'?3:2;
  const newrow=[...source.slice(0,cut),...source.slice(cut).map(num)];
  if(JSON.stringify(newrow)!==JSON.stringify(vm.program[map[i]]))throw Error('VM quotient '+i);
}
for(const key of ['start','phase','reject','trampoline','trampolinePop'])if(num(old[key])!==vm[key])throw Error('VM cutpoint '+key);
const h=headerMachine(vm,'group','decode');
const S=vm.stacks,loader=blockLoader(h.table,Array(S+1).fill(1),14);
const raw=loader.table,n=raw.length/2,quot=compress(raw),out=quot.table,m=out.length/2;
const newOf=q=>q===n?m:quot.renumber.get(quot.representative[q]);
let mapped=0;
for(let q=0;q<n;q++){
 const j=newOf(q);if(j===undefined)continue;mapped++;
 for(let b=0;b<=1;b++){
   const a=raw[2*q+b],v=out[2*j+b];
   if((a&3)!==(v&3)||newOf(a>>>2)!==(v>>>2))throw Error('physical quotient '+q);
 }
}
if(newOf(0)!==0||m>100000)throw Error('count or start '+m);
let c=0,pos=0;const tape=new Set();
function tick(){
  const a=out[2*c+Number(tape.has(pos))];if(a&1)tape.add(pos);else tape.delete(pos);
  pos+=a&2?1:-1;c=a>>>2;
}
for(let i=0;i<loader.steps;i++)tick();
if(c!==newOf(loader.offset+h.start))throw Error('cold loader');
const home=pos,mask=[...tape].filter(v=>v<home-h.width-2).sort((a,b)=>a-b);
const target=new Set(mask),last=h.addresses.indexOf(vm.trampolinePop);
for(let j=0;j<h.width;j++)if((last>>j)&1)target.add(home-3-j);
for(let j=0;j<=S;j++)target.add(home+2*j+1);
const phase=newOf(loader.offset+h.entry[vm.phase]);
let initializer=loader.steps;
while(!(c===phase && pos===home-2 && tape.size===target.size && [...tape].every(x=>target.has(x)))){
 if(initializer>=100000)throw Error('initializer bounds');
 tick();initializer++;
}
const rows=[];
for(let q=0;q<m;q++)for(let b=0;b<2;b++){const a=out[2*q+b];rows.push([q,b,a&1,a&2?'R':'L',a>>>2].join(' '));}
const tableSha=save('q_small.tm',rows.join('\n')+'\n');
const actionsSha=save('q_small.actions.json',JSON.stringify(Array.from(out))+'\n');
const physicalMap=Array.from({length:n+1},(_,i)=>newOf(i)??-2);
const mapSha=save('q_physical_quotient_map.json',JSON.stringify(physicalMap)+'\n');
const res={sourceVM:old.program.length,vm:vm.program.length,rawWorkingStates:n,
 workingStates:m,printedRows:2*m,rawControlsInquotient:mapped,rounds:quot.rounds,tableSha,actionsSha,mapSha,
 layout:{home,head:home-2,immutable:mask,header_width:h.width,last_address:last,phase,stacks:S,slot:vm.candidate,initializer},
 originalVM:hash(oldBytes),reducedVM:hash(read('q_reduced_vm.json')),vmQuotientMap:hash(read('q_vm_quotient_map.json'))};
save('q_small.json',JSON.stringify(res,null,2)+'\n');console.log(JSON.stringify(res));
