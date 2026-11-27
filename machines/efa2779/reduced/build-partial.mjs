import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

import {makeRomProgram,reorder,frequencyOrder} from '../rom/stored.mjs';
import {headerMachine} from './header.mjs';
import {cover,foldPartial} from './partial.mjs';
const dir=new URL('.',import.meta.url);
function generated(spec,width){
 const base=makeRomProgram(spec),vm=reorder(base,frequencyOrder(base)),b=headerMachine(vm,'group','decode');
 const coverage=cover(vm,b,width),result=[false,true].map(reverse=>{
  const g=foldPartial(coverage.table,coverage.mask,reverse);
  return {...g,reverse};}).sort((a,b)=>a.table.length-b.table.length);
 return {best:result[0],alt:result.map(g=>[g.reverse,g.table.length/2,g.rounds]),stats:coverage.stats,
   raw:coverage.table.length/2,width};
}
const target=generated(JSON.parse(readFileSync(new URL('../rom/spec.json',import.meta.url))),16),toy=generated({rules:[{name:'toy',head:[0],premises:[]}],goal:[0]},4);
function flatRun(table,limit){
 let p=0,q=0,n=0;const ones=new Set();
 while(q!==table.length/2&&n<limit){const a=table[2*q+Number(ones.has(p))];if(a&1)ones.add(p);else ones.delete(p);
   p+=a&2?1:-1;q=a>>>2;n++;}
 if(q!==table.length/2)throw Error('synthetic folded table lost halt');return n;
}
const table=target.best.table,states=table.length/2,filename='efa'+states+'.tm';
const text=Array.from(table,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const report={filename,states,sha256:createHash('sha256').update(text).digest('hex'),variants:target.alt,coverage:target.stats,
 toy:{states:toy.best.table.length/2,steps:flatRun(toy.best.table,500000)}};
writeFileSync(new URL(filename,dir),text);
writeFileSync(new URL('partial-certificate.json',dir),JSON.stringify({filename,raw:target.raw,final:states,
 width:target.width,map:target.best.remap})+'\n');
writeFileSync(new URL('partial-receipt.json',dir),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify(report));

