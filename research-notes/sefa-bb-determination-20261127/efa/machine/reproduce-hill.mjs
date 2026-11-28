import {readFileSync} from 'node:fs';
const w=JSON.parse(readFileSync('hill-winner.json'));
process.env.LAYOUT=String(w.layout);
const {solve}=await import('./fuseq.mjs');
const {emits,returns,core,startup,vm}=await import('./fusecal.mjs');
const q=solve('raw',w.seed);
const literal=Array.from(q.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
if(q.stats.states!==w.states||literal!==readFileSync('efa'+w.states+'.tm','ascii')||JSON.stringify(q.remap)!==readFileSync('hill-map.json','utf8'))throw Error('reproduction');
console.log(JSON.stringify({...q.stats,emits,returns,core,startup:startup.steps,rom:vm.romBits.length}));
