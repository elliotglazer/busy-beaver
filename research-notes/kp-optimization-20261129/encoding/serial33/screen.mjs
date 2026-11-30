import {getCodes,makeVM} from './codec.mjs';
import {headerMachine} from '../../../kp-z2-hulls-20261128/z2-membership/multicode/efa-fused-20261127/backend/research/fused.mjs';
import {denseLoader} from '../../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/loader.mjs';
import fs from 'node:fs';
const unique=new Set(),results=[];
for(const noise of [0,1,2,3,4,5,6,7,8,9]){
 const codes=getCodes(noise),cs=JSON.stringify(codes);
 if(unique.has(cs))continue;unique.add(cs);
 for(const m of [0,1,2,3,4,5,6,8,10,12])for(const flip of [0,1,2,3,4,5,6,7,11,13,15,17,23,31]){
  const vm=makeVM(codes,m,flip),hd=headerMachine(vm,'group','decode');
  let best;for(const width of [7,8,9]){
   const cold=denseLoader(hd.table,vm.initial,width),score=cold.printer+0.40*cold.converter+0.54*(hd.table.length/2);
   if(!best||score<best.score)best={score,width,raw:cold.table.length/2,rom:vm.records.join('').length,vm:vm.program.length,printer:cold.printer};
  }
  results.push({noise,m,flip,...best,codes});
 }
}
results.sort((a,b)=>a.score-b.score);
fs.writeFileSync(new URL('screen.json',import.meta.url),JSON.stringify(results.slice(0,16),null,2));
console.log(JSON.stringify({cases:results.length,top:results[0]}));
