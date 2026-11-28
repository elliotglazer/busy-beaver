import {solve,raw,mask} from './fuseq.mjs';
import {writeFileSync} from 'node:fs';
import {vm,startup,emits,returns,core} from './fusecal.mjs';
import {createHash} from 'node:crypto';
let best=Number(process.env.BEST??1887);for(let seed=0;seed<Number(process.env.N??60);seed++){const q=solve('raw',seed);if(q.stats.states>=best)continue;best=q.stats.states;
const literal=Array.from(q.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
writeFileSync('fusedcandidate.tm',literal);writeFileSync('fusedcandidate-map.json',JSON.stringify(q.remap));const data={...q.stats,rom:vm.romBits.length,dist:process.env.DIST,flip:process.env.FLIP,m:process.env.M,emits,returns,core,startup:startup.steps,sha256:createHash('sha256').update(literal).digest('hex')};writeFileSync('fusedcandidate.json',JSON.stringify(data));console.log(JSON.stringify(data));}