import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {zRules} from './frozen/rules.mjs';
import {frequencyOrder,reorder,blockLoader} from './frozen/stored.mjs';
import {headerMachine} from './frozen/research/header.mjs';
import {cover,foldPartial} from './frozen/research/partial.mjs';
import {build,bytecode} from './codec.mjs';
const dir=new URL('.',import.meta.url), flat=false,tag=flat?'efa':'z';
const spec=flat?JSON.parse(readFileSync(new URL('../efa-champion-20261127/rom/spec.json',dir))):zRules();
const raw=(m=0,dictionary=[],rawMinimum=Infinity)=>({m,flat,pooled:true,dictionary,rawMinimum});
const base=bytecode(spec,0,raw()),counts=new Map();
for(const r of base.expanded){for(let i=0;i<r.length;i++){let word='';
 for(let j=i;j<r.length&&j<i+22&&/^[01]$/.test(r[j]);j++){word+=r[j];if(word.length>=2)counts.set(word,(counts.get(word)||0)+1);}
}}
const top=[...counts].map(([word,n])=>({word,n,gain:n*(word.length*1.6-4)-word.length*12}))
 .sort((a,b)=>b.gain-a.gain);
const dicts=[[]];
for(const {word} of top.slice(0,35))dicts.push([word]);
const leaders=[...new Set(top.slice(0,14).map(r=>r.word))];
for(let i=0;i<leaders.length;i++)for(let j=i+1;j<leaders.length;j++){
 if(!leaders[i].includes(leaders[j])&&!leaders[j].includes(leaders[i]))dicts.push([leaders[i],leaders[j]]);
}
const options=dicts.map(d=>raw(0,d));
for(const t of [4,16,64,128])for(const m of [0,1,4])options.push(raw(m,[],t));
const price=[];
function create(opt){const base=build(spec,opt.m,opt),vm=reorder(base,frequencyOrder(base)),h=headerMachine(vm,'group','decode');
return {base,vm,h};}
for(const opt of options){const {vm,h}=create(opt),ws=[];
 for(const w of [10,12,14,16,18])ws.push([w,blockLoader(h.quotient.table,vm.initial,w).table.length/2]);
 ws.sort((a,b)=>a[1]-b[1]);price.push({opt:{...opt,rawMinimum:Number.isFinite(opt.rawMinimum)?opt.rawMinimum:null},vm:vm.program.length,rom:vm.romBits.length,ws});
}
price.sort((a,b)=>a.ws[0][1]-b.ws[0][1]);
let best=null;const tested=[];
for(const x of [...price.slice(0,7),...price.filter(y=>!y.opt.dictionary.length&&[null,64].includes(y.opt.rawMinimum)&&y.opt.m<=1)]){
 const {vm,h}=create({...x.opt,rawMinimum:x.opt.rawMinimum??Infinity});
 for(const w of new Set([x.ws[0][0],14,16])){
  const cov=cover(vm,h,w),fold=[false,true].map(reverse=>foldPartial(cov.table,cov.mask,reverse)).sort((a,b)=>a.table.length-b.table.length);
  const rec={option:x.opt,vm:x.vm,rom:x.rom,width:w,states:fold[0].table.length/2,alternate:fold[1].table.length/2,raw:cov.table.length/2,coverage:cov.stats};
  tested.push(rec);if(!best||rec.states<best.rec.states)best={rec,f:fold[0]};}
}
const r=best.rec,t=best.f.table,filename=tag+r.states+'.tm',data=Array.from(t,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const winner={...r,filename,sha256:createHash('sha256').update(data).digest('hex')};
writeFileSync(new URL(filename,dir),data);
writeFileSync(new URL(tag+'-map.json',dir),JSON.stringify({filename,raw:r.raw,final:r.states,width:r.width,map:best.f.remap})+'\n');
writeFileSync(new URL(tag+'-trials.json',dir),JSON.stringify({winner,price,tested},null,2)+'\n');
console.log(JSON.stringify({winner,priced:price.length,folded:tested.length,top:price.slice(0,2)}));

