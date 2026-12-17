// Node.js 18+, no dependencies. Run with "node check-skelet17.js 4".
// Each requested stage is compared with the *raw* five-state transition
// table at every physical return, including a full check of the tape.
// This is an independent finite test, not a proof for all stage numbers.
'use strict';
const assert = require('node:assert/strict');
const K = Number(process.argv[2] ?? 4);
assert(Number.isInteger(K) && 1 <= K && K <= 5, 'choose 1 to 5 (5 is slow)');
const spec = '1RB---_0LC1RE_0LD1LC_1RA1LB_0RB0RA';
const table = spec.replaceAll('_','').match(/.../g).map(s =>
  [Number(s[0]), s[1] === 'R' ? 1 : -1, s.charCodeAt(2)-65]);
const tape = new Uint8Array(128 * 4**K);
let q = 0, p = tape.length/2, t = 0, ones = 0;

function step() {
  const old = tape[p], tr = table[2*q + old];
  if (old === undefined) throw Error('exceeded test tape');
  if (tr[2] < 0) throw Error('unexpected halt at step ' + t);
  tape[p] = tr[0];
  ones += tr[0]-old;
  p += tr[1]; q = tr[2]; ++t;
}

function base(k) {
  return [...Array.from({length: 2*k}, (_,i) => 2**(2*k-i)), 0];
}
let x = 1, a = base(1);
const mass = () => x + a.reduce((s,v)=>s+v, 0);

// With x>0, starting at the head and going LEFT, the word is
// (01)^(x-1) 1 (01)^a[0] 1 ... 1 (01)^a[last]. Outside is all zero.
// Matching all cells inside and counting all tape ones checks both tails.
function atBoundary() {
  if (q!==2 || ones !== mass()-1 + a.length) return false;
  let j = p;
  for (let i=-1; i<a.length; ++i) {
    if (i>=0 && tape[j--] !== 1) return false;
    for (let r = i<0 ? x-1 : a[i]; r>0; --r)
      if (tape[j--]!==0 || tape[j--]!==1) return false;
  }
  return true;
}

// Two algebraic checks independent of the rule-by-rule update loop.
// v=[x,a1,...,aL]. D(i,n) counts changes of Gray digit i from 0 to n.
function D(i,n) { return Math.floor((n + 2**(i-1)) / 2**i); }
function regular(v) {
  const L = v.length-1, M = 2**(L-1);
  const u = M - (v[0]+1)/2, w = M/2 + v[1]/2;
  assert(u>=1 && w<2*M);
  const y = [v[2]+M/2+1-2*D(1,u)];
  for (let i=1; i<=L; ++i) {
    const c = i<=L-2 ? 2**(L-i-2) + Number(i===L-2) : 0;
    y.push((v[i+2]??0) + c + 2*D(i,w)-2*D(i+1,u));
  }
  assert.equal(y.filter((t,i)=>t===v[i]+2).length,1);
  assert(y.every((t,i)=>t===v[i] || t===v[i]+2));
  return y;
}
function exceptionalReturn(v) {
  const L = v.length-1, M = 2**(L-1);
  assert.equal(v[0],2*M-3); assert.equal(v[1],3*M);
  assert.equal(v[L],2);
  const y=[1];
  for (let i=1; i<=L+1; ++i) {
    const z = (v[i+1]??0) + Number(i+1===L)
      + D(i+1,2*M-1)-D(i+1,3)+D(i,4*M-1)-D(i,1)+Number(i===L+1);
    assert.equal(z,i===1 ? 4*M-4 : 2**(L+2-i) - 2*(i%2));
    y.push(z);
  }
  return y.concat(0);
}

for (let i=0; i<205; ++i) step();
assert(atBoundary());
console.log('k,M,start,end,raw_steps,ordinary,exceptional,increment,halve,zero,overflow,max_raw_per_return');
for (let k=1; k<=K; ++k) {
  const M = 4**k, start = t, target = base(k+1);
  assert.equal(x,1); assert.deepEqual(a,base(k)); assert.equal(mass(),2*M-1);
  let h=0, o=0, z=0, inc=0, ordinary=0, exceptional=0, max=0;
  let pending = '', prev = null;
  function endBlock() {
    if (!prev) return;
    if (pending === 'HH') {
      assert.deepEqual([x,...a],regular(prev)); ++ordinary;
    }
    else if (pending === 'HO') {
      assert.deepEqual([x,...a],exceptionalReturn(prev)); ++exceptional;
    }
    else throw Error('unexpected return pattern ' + pending);
    pending='';
  }
  do {
    assert(x>0 && mass()<=8*M-1 && a.length<=2*k+5);
    const before = mass(), last = a.length-1;
    let j = -1;
    if (x % 2) {
      for(j=0; j<last && a[j]%2===0; ++j) assert(a[j]>0);
    }
    if (j<last) {
      // Increment. j=-1 changes a[0].
      --x; ++a[j+1]; ++inc;
    } else {
      if (a[last]%2) {
        // Overflow is only interpreted together with the following Zero.
        ++a[last]; a.push(0); ++o; pending += 'O';
      }
      endBlock(); prev = [x,...a];
      --x; ++a[a.length-1]; a.push(0,0); ++z;
    }
    if (!x) {
      x = 1 + a.shift();
      ++h; pending += 'H';
    }
    assert.equal(mass(), 2*M-1+h+o);
    assert(inc <= 144*M*M && z<=3*M);
    const oldT=t;
    do {
      step();
      if (t-oldT>64*(before + a.length+5)) throw Error('return too long');
    } while (!atBoundary());
    max = Math.max(max,t-oldT);
  } while (!(x===1 && a.length===target.length && target.every((v,i)=>a[i]===v)));
  endBlock();
  assert.equal(mass(),8*M-1); assert.equal(ordinary,3*M-1);
  assert.equal(exceptional,1); assert.equal(o,1); assert.equal(h,6*M-1);
  assert.equal(z,3*M);
  console.log([k,M,start,t,t-start,ordinary,exceptional,inc,h,z,o,max].join(','));
}
