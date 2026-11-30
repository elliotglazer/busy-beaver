import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {headerMachine} from '../../../machines/efa1764/backend/research/fused.mjs';
import {checkQuotient,checkLoader} from '../../../machines/z9677/verify.mjs';
import {auditImage} from './audit.mjs';

// Preserve the donor decoder format. Index 8-bit prefixes and compare at most
// 16 recent candidates. Long unaligned overlapping runs are valid LZ sources.
export function packIndexed(bits){
  const src=Array.from(bits).reverse(), seen=new Map(),out=[];
  const gamma=n=>'0'.repeat(Math.floor(Math.log2(n)))+n.toString(2);
  const key=i=>src.slice(i,i+8).join('');
  for(let i=0;i<src.length;){
    const candidates=seen.get(key(i))??[]; let best=0,distance=0,saving=0;
    for(let c=candidates.length-1;c>=0;c--){
      const d=i-candidates[c];if(d>2048)break;
      let n=0;while(i+n<src.length&&src[i+n]===src[i+n-d])n++;
      if(n<3)continue;
      const gain=2*n-1-gamma(d).length-gamma(n-2).length;
      if(gain>saving){saving=gain;best=n;distance=d;}
    }
    const span=best||1;
    if(best)out.push(...[...('1'+gamma(distance)+gamma(best-2))].map(Number));
    else out.push(0,src[i]);
    for(let j=0;j<span;j++){
      const k=key(i+j),bucket=seen.get(k)??[];
      if(bucket.length===16)bucket.shift();bucket.push(i+j);seen.set(k,bucket);
    }
    i+=span;
  }
  const decoded=[];let p=0;
  function read(){if(p>=out.length)throw Error('short LZ input');return out[p++];}
  function integer(){let n=0;while(read()===0)n++;let v=1;while(n--)v=2*v+read();return v;}
  while(p<out.length){
    if(!read()){decoded.push(read());continue;}
    const d=integer(),n=integer()+2;
    assert(d<=decoded.length&&decoded.length+n<=bits.length);
    for(let j=0;j<n;j++)decoded.push(decoded[decoded.length-d]);
  }
  assert.deepEqual(decoded,src);return out;
}

function replayUnpack(vm){
  const stacks=Array.from({length:vm.stacks},()=>[]);let s=-1;
  for(const a of vm.initial){if(a===1)s++;else stacks[s].push(a-2);}
  stacks.forEach(x=>x.reverse());
  let pc=vm.start,count=0;
  while(pc!==vm.setup){
    assert(++count<2e9);
    const [op,i,b,z,o]=vm.program[pc],stack=stacks[i];
    if(op==='push'){stack.push(b);pc=z;}else pc=stack.length?stack.pop()?o:z:b;
  }
  for(let i=0;i<vm.stacks;i++)assert.deepEqual(stacks[i].reverse(),i===vm.rom?vm.romBits:[]);
  return count;
}

function localHeader(h,vm){
  // Position 0 is the first bit of the framed stack image. The register and
  // the two guards occupy negative positions, independent of remote tape.
  const W=h.width,origin=W+3;assert(origin+3<31);
  function advance(q,p,tape,length,lo,hi){for(let i=0;i<length;i++){
    assert(q<h.table.length/2&&p>=lo&&p<=hi);
    const mask=1<<(p+origin),row=h.table[2*q+Number(!!(tape&mask))];
    tape=(row&1)?tape|mask:tape&~mask;p+=row&2?1:-1;q=row>>>2;
  }return [q,p,tape];}
  function scratch(a){let t=0;for(let i=0;i<W;i++)if((a>>>i)&1)t|=1<<(W-i);return t;}
  function group(q){const [op,stack,b]=vm.program[q];
    return h.body[3*h.wide.ids.get('home:'+(op==='pop'?'pop':'push'+b)+':'+stack)];}
  const number=new Map(h.addresses.map((q,i)=>[q,i]));let returns=0,core=0;
  for(const [addr,source] of h.addresses.entries()){
    const row=vm.program[source],targets=row[0]==='push'?[row[3]]:row.slice(2);
    for(const [r,dest] of targets.entries()){
      const stop=dest==='HALT',q=h.body[3*h.wide.ids.get('done:'+r)];
      assert.deepEqual(advance(q,0,scratch(addr),stop?2*W+2:4*W+2,-W-2,0),
        stop?[h.table.length/2,-2,scratch(addr)]:[group(dest),0,scratch(number.get(dest))]);returns++;
    }
  }
  // The block loader promises only the adjacent two zero guards.
  // Exhaust all possible initial address-register words to check overwrite.
  for(let a=0;a<2**W;a++)assert.deepEqual(advance(h.start,0,scratch(a),2*W+4,-W-2,0),[group(vm.start),0,scratch(number.get(vm.start))]);
  for(let q=0;q<h.wide.states.length;q++){
    const kind=h.wide.metadata[q][0],allowed=kind==='trap'||kind==='done'?[]:kind==='home'?[1]:kind==='seek'?[1,2,3]:[0,1,2,3];
    for(const symbol of allowed)for(let neighbor=0;neighbor<4;neighbor++){
      const tape=((neighbor&1)<<(origin-1))|((symbol>>1)<<origin)|((symbol&1)<<(origin+1))|((neighbor>>1)<<(origin+2));
      const [value,dir,dest]=h.wide.states[q][symbol];let s=[h.body[3*q],0,tape],n=0;
      do{assert(++n<=4);s=advance(...s,1,-1,2);}while(s[0]!==h.body[3*dest]||s[1]!==2*dir);
      assert.equal(s[2],(tape&~(3<<origin))|((value>>1)<<origin)|((value&1)<<(origin+1)));core++;
    }
  }
  return {returns,core,initialRegisters:2**W};
}

export function emitCompact(mode,vm,reordered,spec,blockLoader){
  const core=headerMachine(reordered,'group','decode');
  const checks={image:auditImage(spec,vm),header:localHeader(core,reordered),bodyQuotient:checkQuotient(core.table,core.quotient),unpackInstructions:replayUnpack(vm)};
  const candidates=[8,10,12,14,16,18,20,22,24,26,28,30,32].map(width=>{const a=blockLoader(core.quotient.table,reordered.initial,width);return {width,states:a.table.length/2};}).sort((a,b)=>a.states-b.states);
  const win=blockLoader(core.quotient.table,reordered.initial,candidates[0].width);
  checks.loader=checkLoader(win,reordered);
  const bytes=Buffer.from(Array.from(win.table,(a,i)=>[i>>1,i%2,a%2,(a&2)?'R':'L',a>>>2].join(' ')).join('\n')+'\n');
  const receipt={states:win.table.length/2,core:core.quotient.table.length/2,loader:win.offset,loaderWidth:win.width,rules:spec.rules.length,romBits:vm.romBits.length,compressedBits:vm.image.length,sha256:createHash('sha256').update(bytes).digest('hex'),checks,candidates};
  fs.writeFileSync(new URL(mode+'-compact.tm',import.meta.url),bytes);
  fs.writeFileSync(new URL(mode+'-compact.json',import.meta.url),JSON.stringify(receipt,null,2)+'\n');
  console.log(JSON.stringify(receipt));
}

