import {writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {zRules} from '../z1739-v4-20261127/frozen/rules.mjs';
import {build} from '../z1739-v4-20261127/codec.mjs';
import {reorder,frequencyOrder} from '../z1739-v4-20261127/frozen/stored.mjs';
import {headerMachine} from '../z1739-v4-20261127/frozen/research/header.mjs';
import {cover,foldPartial} from '../z1739-v4-20261127/frozen/research/partial.mjs';
import {denseLoader,replay} from './loader.mjs';
const dir=new URL('.',import.meta.url),vm0=build(zRules(),0,{pooled:true,dictionary:['00101']}),vm=reorder(vm0,frequencyOrder(vm0));
const h=headerMachine(vm,'group','decode'),old=cover(vm,h,14),bodyMask=old.mask.subarray(2*old.loader.offset),candidates=[];
for(let width=4;width<=22;width++){const cold=denseLoader(h.table,vm.initial,width);
 candidates.push({width,raw:cold.table.length/2,printer:cold.printer,converter:cold.converter});}
candidates.sort((a,b)=>a.raw-b.raw);
const prices=[];let best=null;
for(const x of candidates.slice(0,5)){
 const c=denseLoader(h.table,vm.initial,x.width),sim=replay(c),mask=sim.used;
 mask.set(bodyMask,2*c.bodyOffset);
 const order=[false,true].map(reverse=>foldPartial(c.table,mask,reverse)).sort((a,b)=>a.table.length-b.table.length);
 const entry={...x,fold:order[0].table.length/2,alternate:order[1].table.length/2,steps:sim.steps,printerSteps:c.printerSteps,head:sim.head,
   left:sim.onesLeft,rawBits:c.packedBits,delimiterRun:c.stop,maxInputZeroRun:c.max,bodyOffset:c.bodyOffset,phaseRows:mask.subarray(0,2*c.bodyOffset).reduce((a,b)=>a+b,0),
   marked:mask.reduce((a,b)=>a+b,0)};
 prices.push(entry);if(!best||entry.fold<best.entry.fold)best={entry,fold:order[0],mask};
}
const t=best.fold.table,filename='z'+t.length/2+'.tm',text=Array.from(t,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const summary={filename,sha256:createHash('sha256').update(text).digest('hex'),winner:best.entry,prices,candidates};
writeFileSync(new URL(filename,dir),text);
writeFileSync(new URL('map.json',dir),JSON.stringify({filename,raw:best.entry.raw,final:best.entry.fold,width:best.entry.width,map:best.fold.remap})+'\n');
writeFileSync(new URL('mask.bin',dir),best.mask);
writeFileSync(new URL('receipt.json',dir),JSON.stringify(summary,null,2)+'\n');
console.log(JSON.stringify({winner:summary.winner,sha256:summary.sha256,prices:prices.map(p=>[p.width,p.fold])}));
