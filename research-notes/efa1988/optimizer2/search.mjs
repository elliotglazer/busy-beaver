import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from './bytecode.mjs';
import {reorder,frequencyOrder,blockLoader} from './backend/stored.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {cover,foldPartial} from './backend/research/partial.mjs';
const dir=new URL('.',import.meta.url),spec=JSON.parse(readFileSync(new URL('source/spec.json',dir)));
const prices=[];
for(const unary of [false,true])for(const m of [0,1,2,3,4,5,6,8]){
 const opt={pooled:true,unary},base=build(spec,m,opt),vm=reorder(base,frequencyOrder(base)),h=headerMachine(vm,'group','decode');
 const widths=[10,12,14,16,18].map(width=>({width,states:blockLoader(h.quotient.table,vm.initial,width).table.length/2})).sort((a,b)=>a.states-b.states);
 prices.push({m,opt,n:vm.program.length,bits:vm.romBits.length,header:h.width,widths});
}
prices.sort((a,b)=>a.widths[0].states-b.widths[0].states);
const trials=prices.slice(0,4);
for(const p of prices.filter(p=>p.opt.unary).slice(0,2))for(const keepPool of [false,true]){
 trials.push({...p,opt:{...p.opt,keepPool,deferCursor:true}});
}
let best;
const evaluated=[];
for(const p of trials){
 const base=build(spec,p.m,p.opt),vm=reorder(base,frequencyOrder(base)),h=headerMachine(vm,'group','decode');
 for(const width of [p.widths[0].width,p.widths[1].width]){
  const cov=cover(vm,h,width);
  for(const rev of [false,true]){
   const folded=foldPartial(cov.table,cov.mask,rev),t={m:p.m,opt:p.opt,n:vm.program.length,bits:vm.romBits.length,header:h.width,width,reverse:rev,
     states:folded.table.length/2,raw:cov.table.length/2,coverage:cov.stats};
   evaluated.push(t);if(!best||t.states<best.info.states)best={info:t,folded};
  }
 }
}
const table=best.folded.table,filename='efa'+table.length/2+'.tm';
const text=Array.from(table,(v,i)=>[i>>1,i%2,v&1,v&2?'R':'L',v>>>2].join(' ')).join('\n')+'\n';
best.info.filename=filename;best.info.sha256=createHash('sha256').update(text).digest('hex');
writeFileSync(new URL(filename,dir),text);
writeFileSync(new URL('candidate-map.json',dir),JSON.stringify({raw:best.info.raw,final:best.info.states,map:best.folded.remap})+'\n');
writeFileSync(new URL('bounded-search.json',dir),JSON.stringify({best:best.info,prices,evaluated},null,2)+'\n');
console.log(JSON.stringify({best:best.info,prices:prices.map(p=>[p.m,p.opt.unary,p.n,p.bits,p.header,p.widths[0]])}));
