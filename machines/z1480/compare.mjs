import fs from 'node:fs';
import assert from 'node:assert/strict';
import {makeVM} from '../z1618-20261127/search.mjs';
import {headerMachine as oldHeader} from '../z1618-20261127/backend/research/header.mjs';
import {headerMachine as newHeader} from '../efa1764/backend/research/fused.mjs';
import {denseLoader} from '../z1618-20261127/loader.mjs';
const vm=makeVM(0,4),old=oldHeader(vm,'group','decode'),fresh=newHeader(vm,'group','decode');
const bin=denseLoader(fresh.table,vm.initial,8), offset=bin.bodyOffset;
const baseBin=denseLoader(old.table,vm.initial,8);
assert.equal(offset,baseBin.bodyOffset);
assert.deepEqual(baseBin.table.slice(0,2*offset),bin.table.slice(0,2*offset));
assert.deepEqual(baseBin.expected,bin.expected);
const here=new URL('.',import.meta.url),mask=fs.readFileSync(new URL('fused-mask.bin',here));
assert.deepEqual(old.wide.states,fresh.wide.states);
assert.deepEqual(old.addresses,fresh.addresses);
assert.deepEqual(old.binary.table,fresh.binary.table);
const W=old.width;
const used=new Set();
// Translate relative head positions by W+3; all local paths stay in 32 bits.
function advance(h,q,p,tape,length,lo,hi){
  for(let i=0;i<length;i++){
    assert(q>=0&&q<h.table.length/2&&p>=lo&&p<=hi);
    const bit=1<<(p+W+3), symbol=Number(!!(tape&bit)), row=h.table[q*2+symbol];
    if(h===fresh){const key=2*(q+offset)+symbol;assert(mask[key]);used.add(key);}
    tape=(row&1)?(tape|bit):(tape&~bit);
    p+=row&2?1:-1;q=row>>>2;
  }
  return [q,p,tape];
}
function scratch(a){let t=0;for(let i=0;i<W;i++)if((a>>>i)&1)t|=1<<(W-i);return t;}
function group(h,q){const [op,stack,bit]=vm.program[q];return h.body[3*h.wide.ids.get('home:'+(op==='pop'?'pop':'push'+bit)+':'+stack)];}
let paired=0,halts=0,core=0;
for(const [addr,source] of old.addresses.entries()){
  const row=vm.program[source],targets=row[0]==='push'?[row[3]]:row.slice(2,5);
  for(const [out,dest] of targets.entries()){
    const halt=dest==='HALT',oldCount=halt?2*W+2:4*W+4,newCount=halt?oldCount:oldCount-2;
    for(const [h,count] of [[old,oldCount],[fresh,newCount]]){
      const q=h.body[3*h.wide.ids.get('done:'+out)];
      const actual=advance(h,q,0,scratch(addr),count,-W-2,0);
      const expected=halt?[h.table.length/2,-2,scratch(addr)]:[group(h,dest),0,scratch(old.addresses.indexOf(dest))];
      assert.deepEqual(actual,expected);
    }
    paired++;if(halt)halts++;
  }
}
for(const h of [old,fresh]){
  assert.deepEqual(advance(h,h.start,0,0,2*W+4,-W-2,0),[group(h,vm.start),0,scratch(old.addresses.indexOf(vm.start))]);
}
for(let q=0;q<old.wide.states.length;q++){
  const kind=old.wide.metadata[q][0];
  const allowed=kind==='trap'||kind==='done'?[]:kind==='home'?[1]:kind==='seek'?[1,2,3]:[0,1,2,3];
  for(const symbol of allowed)for(let neighbor=0;neighbor<4;neighbor++){
    const origin=W+3;
    const tape=((neighbor&1)<<(origin-1))|((symbol>>1)<<origin)|((symbol&1)<<(origin+1))|((neighbor>>1)<<(origin+2));
    const [write,destDir,dest]=old.wide.states[q][symbol];
    for(const h of [old,fresh]){
      let s=[h.body[3*q],0,tape];let k=0;
      do{assert(k++<4);s=advance(h,...s,1,-1,2);}while(s[0]!==h.body[3*dest]||s[1]!==2*destDir);
      assert.equal(s[2],(tape&~(3<<origin))|((write>>1)<<origin)|((write&1)<<(origin+1)));
    }
    core++;
  }
}
console.log(JSON.stringify({pairedReturnAndEmission:paired,halting:halts,core,coveredBodyRows:used.size,addressWidth:W}));
