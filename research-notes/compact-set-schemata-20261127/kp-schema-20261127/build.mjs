import {writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {kpRules} from './kp-rules.mjs';
import {build} from '../z1739-v4-20261127/codec.mjs';
import {reorder,frequencyOrder} from '../z1739-v4-20261127/frozen/stored.mjs';
import {headerMachine} from '../z1739-v4-20261127/frozen/research/header.mjs';
import {checkGlue} from '../z1739-v4-20261127/frozen/research/check-glue.mjs';
import {cover,foldPartial} from '../z1739-v4-20261127/frozen/research/partial.mjs';
import {checkLoader,checkBinary} from '../z1739-v4-20261127/frozen/verify.mjs';
const forms=['I','A','M','E'],judges=['Th','N','W','D','NF','VS','Sub','BD'];
function encodeSpec(spec){
 const freq=new Map(),groups=[['S'],forms.slice(),judges.slice()];
 function count(t){if(typeof t==='string')return;freq.set(t[0],(freq.get(t[0])??0)+1);t.slice(1).forEach(count)}
 for(const r of spec.rules)[r.head,...r.premises].forEach(count);
 const trees=[['0']];
 for(let n=1;n<=4;n++){const list=[];for(let i=0;i<n;i++)for(const a of trees[i])for(const b of trees[n-1-i])list.push('1'+a+b);trees.push(list)}
 const tags={};for(const g of groups)g.sort((a,b)=>(freq.get(b)??0)-(freq.get(a)??0)).forEach((s,i)=>tags[s]=trees.flat()[i]);
 function enc(t){
  if(typeof t==='string')return [t];
  if(['F','Z'].includes(t[0]))return [0];
  const out=[1,...Array.from(tags[t[0]],Number)];
  for(let i=1;i<t.length;i++){if(i+1<t.length)out.push(1);out.push(...enc(t[i]));}
  return out;
 }
 return {goal:enc(spec.goal),rules:spec.rules.map(r=>({head:enc(r.head),premises:r.premises.map(enc)})),tags};
}
const summaries=[];
for(const [strong,weak,simplify] of [[false,false],[true,false],[true,true],[true,2],[true,3],[true,4],[true,3,true],[true,4,true]]){
 const spec=kpRules(strong,weak,simplify),flat=encodeSpec(spec),prefix=simplify?(weak===4?'flat-open':'open'):weak===4?'flat':weak===3?'indrule':weak===2?'no-pair':weak?'compact':strong?'strong':'split';
 const base=build(flat,0,{flat:true,pooled:true,dictionary:['00101']});
 const vm=reorder(base,frequencyOrder(base)),header=headerMachine(vm,'group','decode');
 const cov=cover(vm,header,14);
 const options=[false,true].map(b=>foldPartial(cov.table,cov.mask,b));options.sort((a,b)=>a.table.length-b.table.length);
 const best=options[0],table=best.table,states=table.length/2;
 const bytes=Array.from(table,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
 writeFileSync(prefix+'.tm',bytes);
 writeFileSync(prefix+'-rules.json',JSON.stringify(spec,null,2)+'\n');
 if(best.remap[0]!==0 || Math.max(...best.remap)!==states-1)throw Error('start/image');
 if(prefix==='open'){
   writeFileSync('open-raw.tm',Array.from(cov.table,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n');
   writeFileSync('open-mask.bin',cov.mask);
   writeFileSync('open-map.json',JSON.stringify(best.remap)+'\n');
 }
 if(prefix==='open')writeFileSync('winner-init.json',JSON.stringify({initial:vm.initial,entry:best.remap[cov.loader.offset],steps:cov.loader.steps,rom:vm.romBits.join(''),codes:base.codes,records:base.records,goal:flat.goal})+'\n');
 const result={variant:prefix,clauses:spec.rules.length,romBits:vm.romBits.length,vmRows:vm.program.length,states,rows:2*states,sha256:createHash('sha256').update(bytes).digest('hex'),tags:flat.tags,startup:checkLoader(cov.loader,vm),windows:checkBinary(header.wide,header.binary),glue:checkGlue(vm,header)};
 for(let i=0;i<cov.table.length;i++)if(cov.mask[i]){const q=i>>1,b=i%2,act=cov.table[i],oldTarget=act>>>2,newAct=table[2*best.remap[q]+b];if((newAct%4)!==(act%4)||(newAct>>>2)!==(oldTarget===cov.table.length/2?states:best.remap[oldTarget]))throw Error('square');}
 summaries.push(result);console.log(prefix,states,vm.romBits.length,result.sha256);
}
writeFileSync('receipt.json',JSON.stringify(summaries,null,2)+'\n');







