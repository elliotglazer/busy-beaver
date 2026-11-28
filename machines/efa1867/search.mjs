import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
const src=path.resolve(process.argv[2]), dest=path.resolve(process.argv[3]), rounds=Number(process.argv[4]||180);
const {raw,mask}=await import(pathToFileURL(path.join(src,'quotient.mjs')));
const n=raw.length>>1,live=Array.from({length:n},(_,i)=>i).filter(i=>mask[2*i]||mask[2*i+1]);
let best=JSON.parse(fs.readFileSync(path.join(src,'map.json'))).map.slice(), record=Math.max(...best)+1;
let s=31704723;function rand(){s^=s<<13;s^=s>>>17;s^=s<<5;return (s>>>0)/4294967296}
function shuffle(a){for(let i=a.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[a[j],a[i]]=[a[i],a[j]];}return a}
fs.mkdirSync(dest,{recursive:true});
for(let trial=0;trial<rounds;trial++){
 let p=Int32Array.from({length:n+1},(_,i)=>i), sz=new Int32Array(n+1).fill(1),rows=Int32Array.from(raw,(v,i)=>mask[i]?v:-1);
 function root(a){while(p[a]!==a)a=p[a];return a}
 function join(i,j){const stack=[i,j],log=[];while(stack.length){
  let a=root(stack.pop()),b=root(stack.pop());if(a===b)continue;
  if(a===n||b===n||[0,1].some(k=>rows[2*a+k]>=0&&rows[2*b+k]>=0&&((rows[2*a+k]^rows[2*b+k])&3))){
   for(let u=log.length-5;u>=0;u-=5){let w=log[u];p[log[u+1]]=log[u+1];sz[w]=log[u+2];rows[2*w]=log[u+3];rows[2*w+1]=log[u+4]}return false;
  }
  if(sz[a]<sz[b])[a,b]=[b,a];log.push(a,b,sz[a],rows[2*a],rows[2*a+1]);p[b]=a;sz[a]+=sz[b];
  for(let k=0;k<2;k++){let x=rows[2*a+k],y=rows[2*b+k];if(x<0)rows[2*a+k]=y;else if(y>=0)stack.push(x>>>2,y>>>2)}
 }return true}
 const classes=Array.from({length:record},()=>[]);for(let q of live)classes[best[q]].push(q);
 const perturb=[0,.07,.12,.22,.32,.45,.65][trial?1+(trial%6):0];
 for(let cls of shuffle(classes)){if(cls.length>1&&rand()>=perturb)for(let j=1;j<cls.length;j++)if(!join(cls[0],cls[j]))throw Error('inconsistent starting partition')}
 let order=shuffle(live.filter(q=>root(q)===q));
 if(trial%3===1)order.sort((a,b)=>Number(rows[2*a]>=0&&rows[2*a+1]>=0)-Number(rows[2*b]>=0&&rows[2*b+1]>=0));
 const past=[];for(let qa of order){let a=root(qa);if(a!==qa)continue;
  for(let qb of past){let b=root(qb);if(a===b)continue;let a0=rows[2*a],a1=rows[2*a+1],b0=rows[2*b],b1=rows[2*b+1];
   if(a0>=0&&b0>=0&&((a0^b0)&3)||a1>=0&&b1>=0&&((a1^b1)&3))continue;
   if(join(a,b))break;
  }past.push(qa)}
 const roots=[...new Set([root(0),...live.map(root)])];if(roots.length>=record)continue;
 const rank=new Map(roots.map((q,i)=>[q,i])), map=Array.from({length:n},(_,i)=>mask[2*i]||mask[2*i+1]?rank.get(root(i)):-1);
 const out=roots.flatMap((q,i)=>[0,1].map(b=>{let a=rows[2*q+b];return a<0?4*i+2+b:4*((a>>>2)===n?roots.length:rank.get(root(a>>>2)))+(a&3)}));
 for(let j=0;j<raw.length;j++)if(mask[j]){let a=raw[j],t=a>>>2;if(out[2*map[j>>1]+(j&1)]!==4*(t===n?roots.length:map[t])+(a&3))throw Error('map mismatch')}
 best=map;record=roots.length;const tm=out.map((a,j)=>[j>>1,j&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
 fs.writeFileSync(path.join(dest,'efa'+record+'.tm'),tm);fs.writeFileSync(path.join(dest,'efa'+record+'-map.json'),JSON.stringify({map,trial,record}));console.log(JSON.stringify({trial,record}));
}
console.log(JSON.stringify({finished:rounds,record}));

