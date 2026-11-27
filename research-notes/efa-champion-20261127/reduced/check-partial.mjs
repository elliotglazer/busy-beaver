import { readFileSync } from 'node:fs';

import { makeRomProgram,reorder,frequencyOrder } from '../rom/stored.mjs';
import { headerMachine } from './header.mjs';
import { cover } from './partial.mjs';
const dir=new URL('.',import.meta.url),get=n=>readFileSync(new URL(n,dir),'utf8');
function parse(text) {
 if(!text.endsWith('\n'))throw Error('literal has no final newline');
 const rows=text.slice(0,-1).split('\n'),n=rows.length/2;
 if(!Number.isInteger(n)||n<1)throw Error('bad row count');
 return Int32Array.from(rows,(line,i)=>{
   const m=/^(0|[1-9][0-9]*) ([01]) ([01]) ([LR]) (0|[1-9][0-9]*)$/.exec(line);
   if(!m||Number(m[1])!==(i>>1)||Number(m[2])!==i%2||Number(m[5])>n)
     throw Error('bad literal row');
   return 4*Number(m[5])+2*Number(m[4]==='R')+Number(m[3]);
 });
}
function verify(original,observed,published,certificate) {
 const map=certificate.map,n=original.length/2,m=published.length/2;
 if(map.length!==n||map[0]!==0||certificate.raw!==n||certificate.final!==m||
  map.some(x=>!Number.isInteger(x)||x< -1||x>=m))throw Error('bad projection map');
 let checked=0,halt=0;const targeted=new Set();
 for(let i=0;i<original.length;i++)if(observed[i]){
   const z=original[i],t=z>>>2,from=map[i>>1],to=t===n?m:map[t];
   if(from<0||to<0||published[2*from+i%2]!==4*to+z%4)throw Error('literal violates observed equation');
   checked++;targeted.add(from);if(to===m)halt++;
 }
 if(!halt||targeted.size!==m)throw Error('uncovered class or missing halt');
 return {checked,haltRows:halt,classes:targeted.size};
}
const c=JSON.parse(get('partial-certificate.json')),vm0=makeRomProgram(JSON.parse(readFileSync(new URL('../rom/spec.json',import.meta.url)))),vm=reorder(vm0,frequencyOrder(vm0));
const b=headerMachine(vm,'group','decode'),cov=cover(vm,b,c.width),out=parse(get(c.filename));
const result=verify(cov.table,cov.mask,out,c);
const mixed=out.slice(),first=cov.mask.indexOf(1);
mixed[2*c.map[first>>1]+first%2]^=1;
try{verify(cov.table,cov.mask,mixed,c);throw Error('corrupt folded table passed');}
catch(e){if(e.message!=='literal violates observed equation')throw e;}
console.log(JSON.stringify({...result,rejectedCorruption:true}));

