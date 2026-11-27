import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from './bytecode.mjs';
import {reorder,frequencyOrder} from './backend/stored.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {cover,foldPartial} from './backend/research/partial.mjs';
import {denseLoader,replay} from './loader.mjs';
const dir=new URL('.',import.meta.url);
export const spec=JSON.parse(readFileSync(new URL('./source/spec.json',dir)));
export function source(flip=0){return build(spec,6,{pooled:true,unary:true,keepPool:true,deferCursor:true,goalRecord:true,flip});}
export function makeVM(flip=0){const vm=source(flip);return reorder(vm,frequencyOrder(vm));}
const sha=x=>createHash('sha256').update(x).digest('hex');
const save=(name,value)=>writeFileSync(new URL(name,dir),JSON.stringify(value,null,2)+'\n');
function main(){
 const masks=new Set([0,4095]);for(let i=0;i<12;i++){masks.add(1<<i);masks.add(4095^(1<<i));}
 let seed=0x6efa1922;while(masks.size<128){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;masks.add(seed&4095);}
 const ranks=[],base=source();
 for(const flip of masks){const original=source(flip),vm=makeVM(flip),h=headerMachine(vm,'group','decode');
  if(original.records.some((x,i)=>x.length!==base.records[i].length)||original.bootstrap.length!==base.bootstrap.length||Object.keys(original.codes).length!==13)throw Error('lengths');
  for(const width of [7,8,9]){const c=denseLoader(h.table,vm.initial,width);ranks.push({m:6,flip,width,raw:c.table.length/2,engine:h.table.length/2,printer:c.printer,converter:c.converter,marker:c.stop,vm:vm.program.length,rom:vm.romBits.length});}}
 ranks.sort((a,b)=>a.raw-b.raw||a.flip-b.flip||a.width-b.width);save('ranks.json',{seed:'0x6efa1922',orientations:[...masks],ranks});
 console.log(JSON.stringify({priced:ranks.length,bestRaw:ranks[0],baseline:ranks.find(x=>x.flip===0&&x.width===8)}));
 const choices=ranks.slice(0,8);if(!choices.some(x=>x.flip===0&&x.width===8))choices.push(ranks.find(x=>x.flip===0&&x.width===8));
 const prices=[];let best;
 for(const ent of choices){const vm=makeVM(ent.flip),h=headerMachine(vm,'group','decode'),old=cover(vm,h,14),c=denseLoader(h.table,vm.initial,ent.width),sim=replay(c),mask=sim.used;
  mask.set(old.mask.subarray(old.loader.offset*2),c.bodyOffset*2);
  const fs=[false,true].map(reverse=>({reverse,...foldPartial(c.table,mask,reverse)})).sort((a,b)=>a.table.length-b.table.length);
  const entry={...ent,final:fs[0].table.length/2,alternate:fs[1].table.length/2,reverse:fs[0].reverse,startup:sim.steps,home:sim.head,left:sim.onesLeft,printerSteps:c.printerSteps,rawBits:c.packedBits,marked:mask.reduce((a,b)=>a+b,0),codes:vm.codes};
  prices.push(entry);console.log(JSON.stringify({fold:prices.length,flip:ent.flip,width:ent.width,final:entry.final,startup:entry.startup}));
  if(ent.flip===0&&ent.width===8&&entry.final!==1922)throw Error('frozen baseline discrepancy');
  if(!best||entry.final<best.entry.final)best={entry,fold:fs[0],mask};}
 const {entry,fold,mask}=best,filename='efa'+entry.final+'.tm',literal=Array.from(fold.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
 writeFileSync(new URL(filename,dir),literal);save('map.json',{entry,map:fold.remap,filename});writeFileSync(new URL('mask.bin',dir),mask);
 save('receipt.json',{filename,sha256:sha(literal),winner:entry,prices,orientations:128,rawPrices:ranks.length,folded:prices.length,sourceSHA256:sha(readFileSync(new URL('./source/spec.json',dir)))});
 console.log(JSON.stringify({winner:entry,sha256:sha(literal)}));
}
if(process.argv[1]?.endsWith('search.mjs'))main();
