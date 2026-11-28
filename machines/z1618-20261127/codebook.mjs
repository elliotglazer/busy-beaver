import {writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {source} from './search.mjs';

const baseline=source(0,0), selected=source(0,4);
function assert(ok,message){if(!ok)throw Error(message);}
function decode(record,codes){
 const leaves=Object.entries(codes),result=[];
 let position=0;
 while(position<record.length){
  const start=position,choices=leaves.filter(([,word])=>record.startsWith(word,position));
  assert(choices.length===1,'ambiguous or truncated opcode');
  const [op,word]=choices[0];position+=word.length;
  const middle=position;
  if(op==='C'){while(record[position]==='0')position++;assert(record[position++]==='1','unterminated field operand');}
  result.push({op,start,middle,end:position});
 }
 return result;
}
const swapped=w=>w.startsWith('10')?w.slice(0,2)+(w[2]==='0'?'1':'0')+w.slice(3):w;
function compare(before,after){
 let operands=0,operations=0,changedBits=0;
 for(const [op,word] of Object.entries(before.codes))assert(swapped(word)===after.codes[op],'wrong codebook leaf');
 for(let i=0;i<before.records.length;i++){
  const x=before.records[i],y=after.records[i];
  const ax=decode(x,before.codes),ay=decode(y,after.codes);
  assert(JSON.stringify(ax)===JSON.stringify(ay),'record operation or boundary changed');
  let rebuilt='';
  for(const {op,start,middle,end} of ax){
   const code=x.slice(start,middle),operand=x.slice(middle,end);rebuilt+=swapped(code)+operand;operations++;
   if(op==='C')operands++;
   if(code.startsWith('10'))changedBits++;
  }
  assert(rebuilt===y,'record encoding or unary operand changed');
 }
 return {records:before.records.length,operations,operands,changedBits};
}
const counts=compare(baseline,selected);
const corrupted={...selected,codes:{...selected.codes,P:selected.codes.C}};
let rejected=false;try{compare(baseline,corrupted);}catch(e){if(e.message!=='wrong codebook leaf')throw e;rejected=true;}
assert(rejected,'mismatched decoder passed');
const joined=selected.records.join('');assert(joined.length===5862,'wrong ROM size');
const report={...counts,bits:joined.length,codebook:selected.codes,oldMaxZeroRun:Math.max(...(baseline.records.join('').match(/0+/g)||[]).map(w=>w.length)),newMaxZeroRun:Math.max(...(joined.match(/0+/g)||[]).map(w=>w.length)),mismatchedDecoderRejected:rejected,sha256:createHash('sha256').update(Uint8Array.from(joined,Number)).digest('hex')};
writeFileSync(new URL('codebook-receipt.json',import.meta.url),JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify(report));
