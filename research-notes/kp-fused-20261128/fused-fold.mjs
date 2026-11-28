import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {makeVM} from './schema.mjs';
import {headerMachine} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/research/header.mjs';
import {denseLoader} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/loader.mjs';
import {foldPartial} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/research/partial.mjs';
const here=new URL('.',import.meta.url);
const original=new URL('../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/',here);
import {machine,mask,emits,returns,core,startup} from './fusecal.mjs';
const t=machine.table;
fs.writeFileSync(new URL('fused-raw.json',here),JSON.stringify(Array.from(t))); fs.writeFileSync(new URL('fused-mask.bin',here),mask); fs.writeFileSync(new URL('fused-coverage.json',here),JSON.stringify({emits,returns,core,steps:startup.steps,head:startup.head,left:startup.onesLeft,entry:machine.bodyOffset,marked:mask.reduce((a,b)=>a+b,0)}));
const n=t.length/2, counts={}, getHash=b=>createHash('sha256').update(b).digest('hex');
let best=Infinity;
for(let seed=0;seed<64;seed++){
  // Renaming only, with initial and halt states held fixed.
  const p=Array.from({length:n+1},(_,i)=>i);
  let s=seed||1;
  const rnd=()=>{s=(Math.imul(1664525,s)+1013904223)>>>0;return s/2**32;};
  if(seed){
    const swaps=seed%3===0?n:seed%3===1?16:128;
    for(let k=0;k<swaps;k++){
      const i=1+Math.floor(rnd()*(n-1)), j=1+Math.floor(rnd()*(n-1));
      [p[i],p[j]]=[p[j],p[i]];
    }
  }
  const table=new Int32Array(t.length), allowed=new Uint8Array(mask.length);
  for(let i=0;i<t.length;i++){
    const j=2*p[i>>1]+(i&1);
    table[j]=4*p[t[i]>>>2]+(t[i]&3);allowed[j]=mask[i];
  }
  const r=foldPartial(table,allowed,true), size=r.table.length/2;
  counts[size]=(counts[size]||0)+1;
  if(size>=best)continue;
  best=size;
  const map=p.slice(0,n).map(q=>r.remap[q]);
  const txt=Array.from(r.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
  fs.writeFileSync(new URL('fused.tm',here),txt);
  fs.writeFileSync(new URL('fused.json',here),JSON.stringify({seed,size,raw:n,sha256:getHash(txt),maskHash:getHash(mask),map}));
}
fs.writeFileSync(new URL('fused-results.json',here),JSON.stringify({baseline:"KP1677",cases:64,best,counts},null,2));
console.log(JSON.stringify({best,counts}));
