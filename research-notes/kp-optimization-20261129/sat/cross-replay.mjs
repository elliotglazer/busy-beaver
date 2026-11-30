import fs from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

const here=new URL('.',import.meta.url);
const profile=process.argv[2],prefix=process.argv[3] || profile.split('/').at(-1)+'-winner';
const src=new URL('../'+profile+'/',here);
const read=(name,dir=src)=>fs.readFileSync(new URL(name,dir));
const get=(name,dir=src)=>JSON.parse(read(name,dir));
const hash=x=>createHash('sha256').update(x).digest('hex');
const meta=get(prefix+'.json',here), map=meta.map;
const bitmap=profile==='schema'?'covered.bin':'mask.bin';
const raw=get('raw.json'), mask=read(bitmap), literal=read(prefix+'.tm',here);
const oldReceipt=get(profile==='schema'?'receipt.json':'candidate.json');
const count=meta.size, n=raw.length/2;
assert.equal(meta.sha256,hash(literal));
if(meta.rawSHA256)assert.equal(meta.rawSHA256,hash(Buffer.from(JSON.stringify(raw))));
if(meta.maskSHA256)assert.equal(meta.maskSHA256,hash(mask));
assert.equal(mask.length,raw.length);
assert.equal(map.length,n);
assert.equal(map[0],0);
assert.equal(new Set(map.filter(q=>q>=0)).size,count);
let lines=literal.toString().trimEnd().split('\n');
assert.equal(lines.length,2*count);
const table=lines.map((line,i)=>{
  const cols=line.split(' ');assert.equal(cols.length,5);
  const [q,b,w,d,t]=cols;
  assert.equal(+q,i>>1);assert.equal(+b,i%2);assert(/^[01]$/.test(w));assert(['L','R'].includes(d));
  assert(Number.isInteger(+t)&& +t>=0 && +t<=count);return 4*(+t)+2*(d==='R')+(+w);
});
let checked=0,halts=0;
for(let i=0;i<raw.length;i++){
  assert(mask[i]===0||mask[i]===1);
  if(!mask[i])continue;
  const a=raw[i],t=a>>>2,q=map[i>>>1],s=t===n?count:map[t];
  assert(q>=0&&q<count&&s>=0&&s<=count);
  assert.equal(table[2*q+(i&1)],4*s+(a&3));checked++;if(t===n)halts++;
}
assert.equal(halts,1);
const steps=oldReceipt.startupMoves??get('coverage.json').steps;
const offset=50000,A=new Uint8Array(100000),B=new Uint8Array(100000);
let a=0,b=0,h=offset,k=offset;
for(let i=0;i<steps;i++){
  assert(h>0&&h<A.length-1);assert.equal(h,k);assert.equal(map[a],b);
  const s=2*a+A[h],x=raw[s],y=table[2*b+B[k]];
  assert(mask[s]);assert.equal(x&3,y&3);
  A[h]=x&1;B[k]=y&1;h+=x&2?1:-1;k+=y&2?1:-1;a=x>>>2;b=y>>>2;
}
assert.deepEqual(A,B);assert.equal(map[a],b);
assert.equal(h-offset,oldReceipt.startupHead??get('coverage.json').head);
const receipt={source:profile,raw:n,states:count,coverageRows:checked,haltEdges:halts,startupMoves:steps,finalHead:h-offset,tableSHA256:hash(literal),rawSHA256:hash(read('raw.json')),maskSHA256:hash(mask),programSHA256:hash(read('program.json')),upstreamCount:oldReceipt.states??oldReceipt.size,upstreamTableSHA256:oldReceipt.sha256};
fs.writeFileSync(new URL(prefix+'-verified.json',here),JSON.stringify(receipt,null,2)+'\n');
console.log(receipt);
