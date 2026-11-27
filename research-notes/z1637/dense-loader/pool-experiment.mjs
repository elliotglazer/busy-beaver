import {writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {zRules} from '../z1739-v4-20261127/frozen/rules.mjs';
import {build as original} from '../z1739-v4-20261127/codec.mjs';
import {build,bytecode} from '../efa-optimizer2-20261127/bytecode.mjs';
import {reorder,frequencyOrder} from '../z1739-v4-20261127/frozen/stored.mjs';
import {headerMachine} from '../z1739-v4-20261127/frozen/research/header.mjs';
import {cover,foldPartial} from '../z1739-v4-20261127/frozen/research/partial.mjs';
import {denseLoader,replay} from './loader.mjs';
const root=new URL('.',import.meta.url),originalSpec=zRules(),f=original(originalSpec,0,{pooled:true}).tokens;
export const spec={rules:originalSpec.rules.map(r=>({...r,head:f(r.head),premises:r.premises.map(x=>f(x))})),goal:f(originalSpec.goal)};
export function makeVM(m,unary){const base=build(spec,m,{pooled:true,unary,keepPool:true,deferCursor:true});return reorder(base,frequencyOrder(base));}
export function run(){
 const prices=[];let winner;
 for(const unary of [true,false])for(const m of [0,1,2,3,4,6,8,10,12]){
  const vm=makeVM(m,unary),h=headerMachine(vm,'group','decode'),old=cover(vm,h,14);
  const body=old.mask.subarray(2*old.loader.offset);
  const order=[];for(let w=5;w<=12;w++){const c=denseLoader(h.table,vm.initial,w);order.push([c.table.length/2,w]);}
  order.sort((a,b)=>a[0]-b[0]);for(const [raw,width] of order.slice(0,2)){
   const c=denseLoader(h.table,vm.initial,width),s=replay(c),mask=s.used;mask.set(body,c.bodyOffset*2);
   const folds=[false,true].map(r=>foldPartial(c.table,mask,r)).sort((a,b)=>a.table.length-b.table.length);
   const final=folds[0].table.length/2,entry={m,unary,width,rom:vm.romBits.length,vm:vm.program.length,raw,final,alternate:folds[1].table.length/2,steps:s.steps};
   prices.push(entry);
   if(!winner||final<winner.entry.final)winner={entry,fold:folds[0],mask};
  }
 }
 const text=Array.from(winner.fold.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
 const filename='z'+winner.entry.final+'-pool.tm';
 writeFileSync(new URL(filename,root),text);
 writeFileSync(new URL('pool-map.json',root),JSON.stringify({entry:winner.entry,map:winner.fold.remap,filename})+'\n');
 writeFileSync(new URL('pool-mask.bin',root),winner.mask);
 const summary={filename,sha256:createHash('sha256').update(text).digest('hex'),winner:winner.entry,prices};
 writeFileSync(new URL('pool-prices.json',root),JSON.stringify(summary,null,2)+'\n');
 console.log(JSON.stringify(summary));
}
if(process.argv[1]?.endsWith('pool-experiment.mjs'))run();