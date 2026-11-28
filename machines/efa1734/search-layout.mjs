import {solve} from './fuseq.mjs';
import {writeFileSync,appendFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const layout=Number(process.env.LAYOUT);
let best=Number(process.env.BEST??1737);
for(const seed of [0,5,26,32]){
const q=solve('raw',seed),states=q.stats.states;
appendFileSync('search.ndjson',JSON.stringify({layout,seed,states})+'\n');
if(states>=best)continue;
best=states;
const literal=Array.from(q.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const name='layout'+layout+'-seed'+seed;
writeFileSync(name+'.tm',literal);
writeFileSync(name+'-map.json',JSON.stringify(q.remap));
console.log(JSON.stringify({layout,seed,states,sha:createHash('sha256').update(literal).digest('hex')}));
}
