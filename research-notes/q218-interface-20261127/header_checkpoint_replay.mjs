// Exact binary phase entry, including the raw header's last-address field.
import {headerMachine} from '../efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../efa1988-20261127/backend/stored.mjs';

function expect(value, message) {
  if (!value) throw Error(message);
}

function step(table, c) {
  const a = table[2*c.q + Number(c.tape.has(c.head))];
  if (a & 1) c.tape.add(c.head); else c.tape.delete(c.head);
  c.head += a & 2 ? 1 : -1;
  c.q = a >>> 2;
}

function sameBits(a,b) {
  return a.size === b.size && [...a].every(x=>b.has(x));
}

function word(k) {
  const result = [];
  for (; k > 0; k = Math.floor(k / 2)) result.push(k % 2);
  return result;
}

function symbols(candidate, slots, candidateSlot) {
  const result=[];
  for(let i=0;i<slots;i++) {
    result.push(1);
    if(i===candidateSlot) for(const bit of word(candidate)) result.push(2+bit);
  }
  result.push(1);
  return result;
}

function canonicalTape(home, candidate, vm, h, lastVM, candidateSlot, immutable) {
  const bits = new Set(immutable);
  let at=home;
  for(const s of symbols(candidate,vm.stacks,candidateSlot)) {
    if(s&2) bits.add(at);
    if(s&1) bits.add(at+1);
    at+=2;
  }
  const previousAddress=h.addresses.indexOf(lastVM);
  expect(previousAddress>=0,'missing trampoline');
  for(let j=0;j<h.width;j++)
    if((previousAddress>>>j)&1) bits.add(home-3-j);
  return bits;
}

function trial(initial, candidateSlot, loaderWidth) {
  const scratch=3-candidateSlot, carry=1, phase=2, lastVM=1;
  const vm={stacks:4,start:0,program:[
    ['push',scratch,0,1],
    ['pop',scratch,phase,phase,phase],
    ['pop', candidateSlot, 4,4,3],
    ['push', carry, 0,phase],
    ['push', candidateSlot,1,5],
    ['pop', carry,0,6,6],
    ['push', candidateSlot,0,5],
  ]};
  const h=headerMachine(vm,'group','carry');
  const built=blockLoader(h.table, symbols(initial,vm.stacks,candidateSlot),loaderWidth);
  const control=built.offset+h.entry[phase];
  const c={q:0,head:0,tape:new Set()};
  for(let i=0;i<built.steps;i++) step(built.table,c);
  expect(c.q===built.offset+h.start,'incorrect fixed loader endpoint');
  const home=c.head;
  const immutable=[...c.tape].filter(x=>x<home-h.width-2);
  let moves=0, joins=0, headerControl=false, stale=0;
  const last=initial+18;
  for(let k=initial;k<=last;k++) {
    const wanted=canonicalTape(home,k,vm,h,lastVM,candidateSlot,immutable);
    for(let u=0;;u++) {
      if(c.q===control && c.head===home-2 && sameBits(c.tape,wanted)) break;
      if(c.q===control) stale++;
      expect(u<15000,'failed to reach complete canonical tape');
      step(built.table,c); moves++;
    }
    const implicitOnly=canonicalTape(home,k,vm,h,lastVM,candidateSlot,immutable);
    for(let j=0;j<h.width;j++) implicitOnly.delete(home-3-j);
    if(!sameBits(implicitOnly,c.tape)) headerControl=true;
    expect(c.head===home-2,'wrong absolute head');
    joins++;
    if(k<last) {step(built.table,c); moves++;}
  }
  expect(headerControl===(h.addresses.indexOf(lastVM)!==0),'unexpected address-field comparison');
  return {initial,candidateSlot,loaderWidth,home,loaderSteps:built.steps,immutableLeft:immutable.length,bodyOffset:built.offset,
          phaseControl:control,headerWidth:h.width,lastAddress:h.addresses.indexOf(lastVM),
          rawStates:built.table.length/2,observedCanonicalRows:joins,
          phaseControlWithoutCanonicalTape:stale,comparedPhysicalMoves:moves};
}

const runs=[];
for(const k of [0,1,14,31,62,127,254])
  for(const s of [0,3])
    for(const l of [2,3]) runs.push(trial(k,s,l));
console.log(JSON.stringify({status:'PASS',runs:runs.length,
  canonicalRows:runs.reduce((n,x)=>n+x.observedCanonicalRows,0),
  physicalMoves:runs.reduce((n,x)=>n+x.comparedPhysicalMoves,0),
  unqualifiedPhaseControls:runs.reduce((n,x)=>n+x.phaseControlWithoutCanonicalTape,0),
  example:runs[0],all:runs}));
