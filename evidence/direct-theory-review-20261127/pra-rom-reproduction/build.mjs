import { readFileSync,writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import {makeRomProgram,reorder,frequencyOrder,blockLoader} from './stored.mjs';
import {wideMachine,binaryMachine,compress} from './table.mjs';
import {checkLogical,checkBinary,checkQuotient,checkLoader} from './check-core.mjs';
const dest=n=>fileURLToPath(new URL(n,import.meta.url));
const spec=JSON.parse(readFileSync(dest('spec.json')));
const digest=x=>createHash('sha256').update(x).digest('hex');
const results=[];
for(const packed of [false,true]){
  const original=makeRomProgram(spec,packed);
  const order=frequencyOrder(original), vm=reorder(original,order);
  const wide=wideMachine(vm), binary=binaryMachine(wide,true), body=compress(binary.table);
  let best;
  for(let b=3;b<=48;b++){
    const m=blockLoader(body.table,vm.initial,b);
    if(!best||m.table.length<best.table.length)best=m;
  }
  const rows=best.table;
  const text=Array.from(rows,(a,i)=>[i>>1,i%2,a%2,(a&2)?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
  const file='ordinary-'+(packed?'packed':'rom')+'.tm';
  writeFileSync(dest(file),text);
  const check={stackCases:checkLogical(vm,wide),binaryCases:checkBinary(wide,binary),quotientStates:checkQuotient(binary.table,body),startup:checkLoader(best,vm)};
  const reached=new Set([0]);for(const q of reached)for(const b of [0,1]){
    const r=rows[2*q+b]>>>2;if(r!==rows.length/2)reached.add(r);
  }
  const result={file,states:rows.length/2,reachable:reached.size,sha256:digest(text),packed,order,stacks:vm.stacks,
    rules:spec.rules.length,program:vm.program.length,romBits:vm.romBits.length,imageBits:vm.image.length,
    wide:wide.states.length,binaryBody:binary.table.length/2,body:body.table.length/2,loader:best.offset,
    width:best.width,blocks:best.blocks,pad:best.pad,check};
  console.log(JSON.stringify(result));results.push(result);
}
writeFileSync(dest('receipt.json'),JSON.stringify(results,null,2)+'\n');
