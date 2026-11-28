import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {foldPartial} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/research/partial.mjs';
const here=new URL('.',import.meta.url),read=f=>fs.readFileSync(new URL(f,here));
const raw=JSON.parse(read('fused-raw.json')),mask=read('fused-mask.bin'),n=raw.length/2;
const seed0=JSON.parse(read('fused.json')).seed;
let s=seed0;
function rnd(){s=(Math.imul(1664525,s)+1013904223)>>>0;return s/2**32;}
function mutate(order,k){
  for(let j=0;j<k;j++){
    const a=1+Math.floor(rnd()*(n-1)),b=1+Math.floor(rnd()*(n-1));
    [order[a],order[b]]=[order[b],order[a]];
  }
}
let order=Array.from({length:n+1},(_,q)=>q);
if(seed0)mutate(order,seed0%3===0?n:seed0%3===1?16:128);
let best=Infinity, bestOrder, price=Infinity;const improvements=[];
for(let i=0;i<1536;i++){
  if(i && !(i%256)){order=bestOrder.slice();price=best;}
  const trial=order.slice();
  if(i)mutate(trial,[1,4,16,64][i%4]);
  const t=new Int32Array(raw.length),m=new Uint8Array(raw.length);
  for(let j=0;j<t.length;j++){
    const k=2*trial[j>>1]+(j&1);t[k]=4*trial[raw[j]>>>2]+(raw[j]&3);m[k]=mask[j];
  }
  const r=foldPartial(t,m,true),size=r.table.length/2;
  if(size<=price){order=trial;price=size;}
  if(size>=best)continue;
  best=size;bestOrder=trial;improvements.push([i,size]);
  const map=trial.slice(0,n).map(q=>r.remap[q]);
  const txt=Array.from(r.table,(a,j)=>[j>>1,j&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
  const sha256=createHash('sha256').update(txt).digest('hex');
  fs.writeFileSync(new URL('fused-hill.tm',here),txt);
  fs.writeFileSync(new URL('fused-hill.json',here),JSON.stringify({seed0,i,size,raw:n,sha256,map}));
}
console.log(JSON.stringify({trials:1536,improvements}));
fs.writeFileSync(new URL('fused-hill-results.json',here),JSON.stringify({trials:1536,improvements}));
