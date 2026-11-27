import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from '../bytecode.mjs';
import {reorder,frequencyOrder} from '../backend/stored.mjs';
import {headerMachine} from '../backend/research/header.mjs';
import {cover,foldPartial} from '../backend/research/partial.mjs';
import {denseLoader,replay} from './loader.mjs';
const dir=new URL('.',import.meta.url),spec=JSON.parse(readFileSync(new URL('../source/spec.json',dir)));
const v=build(spec,8,{pooled:true,unary:true,keepPool:true,deferCursor:true}),vm=reorder(v,frequencyOrder(v));
const h=headerMachine(vm,'group','decode'),old=cover(vm,h,14),bodyMask=old.mask.subarray(2*old.loader.offset),candidates=[];
for(let width=4;width<=22;width++){const c=denseLoader(h.table,vm.initial,width);candidates.push({width,raw:c.table.length/2,printer:c.printer,converter:c.converter});}
candidates.sort((a,b)=>a.raw-b.raw);const prices=[];let best;
for(const x of candidates.slice(0,3)){
 const c=denseLoader(h.table,vm.initial,x.width),sim=replay(c),mask=sim.used;mask.set(bodyMask,2*c.bodyOffset);
 const folds=[false,true].map(reverse=>({reverse,...foldPartial(c.table,mask,reverse)})).sort((a,b)=>a.table.length-b.table.length);
 const entry={...x,fold:folds[0].table.length/2,reverse:folds[0].reverse,alternate:folds[1].table.length/2,steps:sim.steps,printerSteps:c.printerSteps,head:sim.head,left:sim.onesLeft,rawBits:c.packedBits,delimiterRun:c.stop,maxInputZeroRun:c.max,bodyOffset:c.bodyOffset,phaseRows:mask.subarray(0,2*c.bodyOffset).reduce((a,b)=>a+b,0),marked:mask.reduce((a,b)=>a+b,0)};
 prices.push(entry);if(!best||entry.fold<best.entry.fold)best={entry,fold:folds[0],mask};
 console.log(JSON.stringify(entry));
}
const t=best.fold.table,filename='efa'+t.length/2+'.tm',text=Array.from(t,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const summary={filename,sha256:createHash('sha256').update(text).digest('hex'),winner:best.entry,prices,candidates};
writeFileSync(new URL(filename,dir),text);writeFileSync(new URL('map.json',dir),JSON.stringify({filename,raw:best.entry.raw,final:best.entry.fold,width:best.entry.width,map:best.fold.remap})+'\n');writeFileSync(new URL('mask.bin',dir),best.mask);writeFileSync(new URL('receipt.json',dir),JSON.stringify(summary,null,2)+'\n');
console.log(JSON.stringify({winner:summary.winner,sha256:summary.sha256}));