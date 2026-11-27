import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from './goal-bytecode.mjs';
import {reorder,frequencyOrder} from '../efa1988-20261127/backend/stored.mjs';
import {headerMachine} from '../efa1988-20261127/backend/research/header.mjs';
import {cover,foldPartial} from '../efa1988-20261127/backend/research/partial.mjs';
import {denseLoader,replay} from '../efa1988-20261127/loader.mjs';
const dir=new URL('.',import.meta.url),source=readFileSync(new URL('../efa1988-20261127/source/spec.json',dir));
if(createHash('sha256').update(source).digest('hex')!=='68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf')throw Error('source changed');
const spec=JSON.parse(source),prices=[];let winner;
for(const m of [2,4,6,8]){
 const base=build(spec,m,{pooled:true,unary:true,keepPool:true,deferCursor:true,goalRecord:true}),vm=reorder(base,frequencyOrder(base)),h=headerMachine(vm,'group','decode');
 const old=cover(vm,h,14),bodyMask=old.mask.subarray(2*old.loader.offset),ws=[];
 for(let width=5;width<=12;width++){const c=denseLoader(h.table,vm.initial,width);ws.push({width,raw:c.table.length/2});}
 ws.sort((a,b)=>a.raw-b.raw);
 for(const {width}of ws.slice(0,2)){
  const c=denseLoader(h.table,vm.initial,width),sim=replay(c),mask=sim.used;mask.set(bodyMask,2*c.bodyOffset);
  const fs=[false,true].map(reverse=>({reverse,...foldPartial(c.table,mask,reverse)})).sort((a,b)=>a.table.length-b.table.length);
  const e={m,width,vm:vm.program.length,rom:vm.romBits.length,raw:c.table.length/2,final:fs[0].table.length/2,alternate:fs[1].table.length/2,reverse:fs[0].reverse,startup:sim.steps,home:sim.head,left:sim.onesLeft,body:h.table.length/2,printer:c.printer,converter:c.converter,stop:c.stop,rawBits:c.packedBits,marked:mask.reduce((a,b)=>a+b,0),codes:base.codes};
  prices.push(e);console.log(JSON.stringify({m,width,vm:e.vm,rom:e.rom,raw:e.raw,final:e.final}));
  if(!winner||e.final<winner.entry.final)winner={entry:e,fold:fs[0],mask};
 }
}
const table=winner.fold.table,name='efa'+table.length/2+'-goal.tm',literal=Array.from(table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
writeFileSync(new URL(name,dir),literal);writeFileSync(new URL('goal-map.json',dir),JSON.stringify({entry:winner.entry,map:winner.fold.remap,filename:name})+'\n');writeFileSync(new URL('goal-mask.bin',dir),winner.mask);
const report={filename:name,sha256:createHash('sha256').update(literal).digest('hex'),winner:winner.entry,prices};
writeFileSync(new URL('goal-prices.json',dir),JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify({winner:report.winner,sha256:report.sha256}));