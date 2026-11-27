import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const dir=new URL('.',import.meta.url),m=JSON.parse(readFileSync(new URL('q_ordinary_search.metadata.json',dir)));
const tab=Int32Array.from(JSON.parse(readFileSync(new URL('q_ordinary_search.actions.json',dir))));
const t=new Uint8Array(200000),off=100000,c=m.canonical;
let q=c.control,p=c.head,steps=1004372779,low=-616,high=4,k=1,last=steps,checks=[];
for(const x of c.leftDebris)t[off+x]=1;
let put=c.home;t[off+put+1]=1;put+=2;t[off+put]=1;t[off+put+1]=1;put+=2;
for(let s=0;s<m.stacks;s++){t[off+put+1]=1;put+=2;}
for(let j=0;j<c.headerWidth;j++)if((c.previousAddress>>j)&1)t[off+c.home-3-j]=1;
function canonical(value){
 const want=new Set(c.leftDebris),bits=value===0?[]:value.toString(2).split('').reverse().map(Number);
 let at=c.home;want.add(at+1);at+=2;
 for(const b of bits){want.add(at);if(b)want.add(at+1);at+=2;}
 for(let s=0;s<m.stacks;s++){want.add(at+1);at+=2;}
 for(let j=0;j<c.headerWidth;j++)if((c.previousAddress>>j)&1)want.add(c.home-3-j);
 for(let x=low;x<=high;x++)if(t[off+x]!==Number(want.has(x)))throw Error('full canonical mismatch '+value+' at '+x);
 return {candidate:value,step:steps,duration:steps-last,head:p,left:low,right:high};
}
for(;;){
 if(q===c.control&&p===c.head){
  const r=canonical(k);checks.push(r);last=steps;console.log(JSON.stringify(r));
  if(k===2)break;k++;
 }
 if(q===m.halt)throw Error('unexpected halt on a small malformed candidate');
 if(++steps>3004372779)throw Error('finite replay budget');
 const a=tab[2*q+t[off+p]];t[off+p]=a&1;p+=(a&2)?1:-1;q=a>>>2;
 low=Math.min(low,p);high=Math.max(high,p);
 if(off+p<0||off+p>=t.length)throw Error('test interval exhausted');
}
const receipt={status:'PASS',scope:'Continuation from the exact Loaded(1) checkpoint already established by phase0; candidate1 rejection and binary carry to Loaded(2), full tape checked',checks,
 tableSha256:m.tableSha256,totalSteps:steps};
writeFileSync(new URL('q-ordinary-physical-phase1.json',dir),JSON.stringify(receipt,null,2)+'\n');
