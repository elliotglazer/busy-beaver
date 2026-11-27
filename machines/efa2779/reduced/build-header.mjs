import { readFileSync,writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

import { makeRomProgram,reorder,frequencyOrder,blockLoader } from '../rom/stored.mjs';
import { checkBinary,checkQuotient,checkLoader } from '../rom/check-core.mjs';
import { headerMachine } from './header.mjs';
import { checkGlue,badGlue } from './check-glue.mjs';
const dir=new URL('.',import.meta.url);
const digest=t=>createHash('sha256').update(t).digest('hex');
function checkInstruction(table,vm,entries) {
  const entrySet=new Set(entries), end=table.length/2;
  let tests=0, maxSteps=0;
  for(let i=0;i<vm.program.length;i++) for(const sample of [[],[0],[1],[0,1,1],[1,0,1]]) {
    const [op,s,b,k,o]=vm.program[i];
    const stacks=Array.from({length:vm.stacks},(_,j)=>[[],[0,1],[1,1,0]][j%3].slice());
    stacks[s]=sample.slice();
    const encode=st=>st.flatMap(a=>[1,...a.map(x=>x+2)]).concat(1).flatMap(v=>[v>>1,v%2]);
    const bits=encode(stacks),cells=new Set();
    for(let j=0;j<bits.length;j++)if(bits[j])cells.add(j);
    for(let j=-100;j<-2;j++)if((i-j)%3===0)cells.add(j);
    let next;
    if(op==='push'){stacks[s].unshift(b);next=k}
    else {const x=stacks[s].shift();next=x===undefined?b:x===0?k:o}
    const want=next==='HALT'?end:entries[next],expected=encode(stacks);
    let p=-2,q=entries[i],steps=0;
    do {
      if(++steps>5000||q===end)throw Error('stuck at instruction '+i);
      const a=table[2*q+Number(cells.has(p))];if(a&1)cells.add(p);else cells.delete(p);
      p+=(a&2)?1:-1;q=a>>>2;
    } while(!entrySet.has(q)&&q!==end);
    if(q!==want||p!==-2)throw Error('bad boundary on instruction '+i+' at '+q+' '+p+' expected '+want);
    for(let j=-2;j<Math.max(expected.length,bits.length)+4;j++)if(Number(cells.has(j))!==(expected[j]??0))
      throw Error('bad file bit '+j+' at '+i);
    maxSteps=Math.max(maxSteps,steps);tests++;
  }
  return {tests,maxSteps};
}
const spec=JSON.parse(readFileSync(new URL('../rom/spec.json',import.meta.url))),ref=makeRomProgram(spec),vm=reorder(ref,frequencyOrder(ref)),variants=[];
const outbound=process.argv.includes('--decode')?'decode':'carry';
for(const ord of ['group','result','original']){
  const b=headerMachine(vm,ord,outbound);variants.push({ord,body:b.quotient.table.length/2,raw:b.table.length/2});
}
variants.sort((a,b)=>a.body-b.body);
const b=headerMachine(vm,variants[0].ord,outbound), loader=blockLoader(b.quotient.table,vm.initial,16), count=loader.table.length/2;
const checks={stack:checkInstruction(b.table,vm,b.entry),windows:checkBinary(b.wide,b.binary),
 quotient:checkQuotient(b.table,b.quotient),startup:checkLoader(loader,vm)};
function integrate() {
  const s={rules:[{name:'fixture',head:[0],premises:[]}],goal:[0]};
  const r=makeRomProgram(s),v=reorder(r,frequencyOrder(r)),h=headerMachine(v,'group',outbound);
  const l=blockLoader(h.quotient.table,v.initial,4);let p=0,q=0,steps=0;const ones=new Set();
  while(q!==l.table.length/2){if(++steps>2000000)throw Error('toy failed');const a=l.table[2*q+Number(ones.has(p))];
    if(a&1)ones.add(p);else ones.delete(p);p+=(a&2)?1:-1;q=a>>>2;}
  return {states:q,steps};
}
checks.toy=integrate();
checks.glue=checkGlue(vm,b);
checks.rejectedGlueMutations=badGlue(vm,b);
const text=Array.from(loader.table,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const filename='efa'+count+'.tm';writeFileSync(new URL(filename,dir),text);
if(readFileSync(new URL(filename,dir),'utf8')!==text)throw Error('text roundtrip');
const report={filename,states:count,sha256:digest(text),predecessor:9840,variants,counts:b.counts,
  raw:b.table.length/2,body:b.quotient.table.length/2,loader:loader.offset,checks};
writeFileSync(new URL(outbound==='decode'?'decoded-header-receipt.json':'header-receipt.json',dir),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify(report));

