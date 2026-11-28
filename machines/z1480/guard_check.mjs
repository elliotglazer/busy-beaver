import fs from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const home=new URL('.',import.meta.url),read=name=>fs.readFileSync(new URL(name,home));
const base=JSON.parse(read('fused-hill.json')),reduced=JSON.parse(read('guarded.json'));
const raw=JSON.parse(read('fused-raw.json')),phase=read('fused-mask.bin'),given=read('guarded-mask.bin');
function literal(name,size,hash){
  const bytes=read(name);
  assert.equal(createHash('sha256').update(bytes).digest('hex'),hash);
  const rows=bytes.toString().trim().split('\n').map((line,i)=>{
    const [q,b,v,d,p]=line.split(' ');
    assert.equal(+q,i>>1);assert.equal(+b,i&1);assert(['0','1'].includes(v)&&['L','R'].includes(d)&&+p>=0&&+p<=size);
    return [+v,d,+p];
  });
  assert.equal(rows.length,size*2);return rows;
}
const t=literal('fused-hill.tm',base.size,base.sha256),out=literal('guarded.tm',reduced.size,reduced.sha256);
const bytes=512,center=16,seen=new Uint8Array(base.size*bytes),symbols=new Uint8Array(2*base.size);
const queue=[0];seen[0]=1;
for(let i=0;i<queue.length;i++){
  const key=queue[i],q=Math.floor(key/bytes),window=key%bytes;
  // A nine-character neighborhood, written in increasing tape coordinates.
  const cells=window.toString(2).padStart(9,'0').split('');
  const b=+cells[4];symbols[2*q+b]=1;
  const [w,d,p]=t[2*q+b];cells[4]=String(w);
  if(p===base.size)continue;
  for(const extension of ['0','1']){
    const next=d==='R'?cells.slice(1).join('')+extension:extension+cells.slice(0,-1).join('');
    const k=bytes*p+parseInt(next,2);if(!seen[k]){seen[k]=1;queue.push(k);}
  }
}
assert.equal(base.map[0],0);assert.equal(reduced.map[0],0);
let checked=0,omitted=0;
for(let i=0;i<phase.length;i++){
  const q=i>>1,b=i&1,old=base.map[q],cover=Number(!!(phase[i]&&symbols[2*old+b]));
  assert.equal(cover,given[i]);
  if(!phase[i])continue;
  const act=raw[i],p=act>>>2,v=act&1,d=act&2?'R':'L';
  assert.deepEqual(t[old*2+b],[v,d,p===base.map.length?base.size:base.map[p]]);
  if(!cover){omitted++;continue;}
  const source=reduced.map[q],dest=p===reduced.map.length?reduced.size:reduced.map[p];
  assert(0<=source&&source<reduced.size&&dest>=0);
  assert.deepEqual(out[2*source+b],[v,d,dest]);
  checked++;
}
console.log(JSON.stringify({states:reduced.size,sha256:reduced.sha256,windowNodes:queue.length,checked,omitted}));
