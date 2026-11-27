// Multi-transition neutral walks over complete pinned ZF decoder scenarios.
const fs = require('fs');
const path = require('path');
const root = __dirname;
const deck = JSON.parse(fs.readFileSync(path.join(root, (process.argv[5] || 'zf-walk-deck.json'))));
const seed = Number(process.argv[2] || 1), roundLimit = Number(process.argv[3] || 800), seconds = Number(process.argv[4] || 50);
let rng = seed >>> 0;
function pick(n) { rng ^= rng<<13; rng ^= rng>>>17; rng ^= rng<<5; return (rng>>>0)%n; }
function shuffle(a) { for(let i=a.length-1;i>0;i--){const j=pick(i+1);[a[j],a[i]]=[a[i],a[j]];} return a; }
const n=deck.n, cases=deck.cases.map(r=>Int32Array.from(r)), original=Int32Array.from(deck.table);
let table=Int32Array.from(original);
const editable=new Set(deck.editable), cap=110, start=Date.now(), deadline=start+seconds*1000;
let touches=[], trials=0, wins=[], rounds=0, timeouts=0, accepted=0;
function play(id,q,h,lo,hi,record=null,marked=null){
 const c=cases[id];
 for(let j=0;j<cap;j++){
  if(h<c[8]||h>=c[9]||q>=n)return false;
  const b=h<32?(lo>>>h)&1:(hi>>>(h-32))&1, row=2*q+b, a=table[row], w=(a>>>1)&1;
  if(record&&editable.has(row)&&marked[row]!==id){marked[row]=id;record[row].push(id,q,h,lo,hi);}
  if(w!==b){if(h<32)lo^=1<<h;else hi^=1<<(h-32);}
  h+=(a&1)?1:-1;q=a>>>2;
  if(q===c[4]&&h===c[5]&&lo===c[6]&&hi===c[7])return true;
 }
 return false;
}
function index(){
 const seen=new Int32Array(2*n); seen.fill(-1);
 touches=Array.from({length:2*n},()=>[]);
 for(let i=0;i<cases.length;i++){
  const c=cases[i]; if(!play(i,c[0],c[1],c[2],c[3],touches,seen))return false;
 }
 return true;
}
function okay(row){
 const h=touches[row];
 for(let i=0;i<h.length;i+=5)if(!play(h[i],h[i+1],h[i+2],h[i+3],h[i+4]))return false;
 return true;
}
function alternatives(row,exclude){
 if(!editable.has(row)||!touches[row].length)return [];
 const result=[],old=table[row];
 for(let a=0;a<4*n;a++){if(a===old||(a>>>2)===exclude)continue;table[row]=a;trials++;if(okay(row))result.push(a);}
 table[row]=old; return shuffle(result);
}
function reach(){
 const seen=new Set(),work=[0];while(work.length){const q=work.pop();if(q===n||seen.has(q))continue;seen.add(q);work.push(table[2*q]>>>2,table[2*q+1]>>>2);}
 return seen;
}
function incoming(q){return Array.from(table.keys()).filter(r=>(r>>>1)!==q&&(table[r]>>>2)===q);}
function hash(){let h=2166136261;for(const v of table)h=Math.imul(h^v,16777619);return h>>>0;}
const bank=[Int32Array.from(table)], known=new Set([hash()]);let target=-1,age=0,stale=0,last=20,attempts=0;
for(;rounds<roundLimit&&Date.now()<deadline;rounds++){
 if(target<0||age>=24||stale>8){
  table=Int32Array.from(bank[pick(bank.length)]);const targets=[];
  for(let z=1;z<n;z++){let rr=incoming(z);if(rr.length&&rr.length<=4&&rr.every(x=>editable.has(x)))targets.push(z);}
  if(!targets.length)break;target=targets[pick(targets.length)];last=incoming(target).length;age=stale=0;attempts++;
 }
 if(!index()){target=-1;timeouts++;continue;}
 let direct=shuffle(incoming(target).filter(r=>editable.has(r)));
 const focus=new Set([target]);for(const r of direct){focus.add(r>>>1);focus.add(table[r^1]>>>2);}
 focus.add(table[2*target]>>>2);focus.add(table[2*target+1]>>>2);
 let rows=shuffle(Array.from(editable));if(pick(5)>0){rows.sort((a,b)=>Number(focus.has(b>>>1)||focus.has(table[b]>>>2))-Number(focus.has(a>>>1)||focus.has(table[a]>>>2)));}
 rows=Array.from(new Set([...direct,...rows.slice(0,50)]));
 let changed=false;
 for(const r of rows){if((r>>>1)===target)continue;const old=table[r];const choices=alternatives(r,target);
  for(const a of choices){table[r]=a;const h=hash();if(!known.has(h)){known.add(h);changed=true;break;}table[r]=old;}
  if(changed)break;if(Date.now()>=deadline)break;
 }
 if(!changed){stale++;continue;}
 accepted++;age++;
 const live=reach();if(live.size<n&&index()){
  wins.push({live:live.size,edits:Array.from(table).flatMap((a,r)=>a===original[r]?[]:[[r,a]])});break;
 }
 const count=incoming(target).length;if(count<last)stale=0;else stale++;last=count;
 if(age===1||pick(7)===0){if(bank.length<120)bank.push(Int32Array.from(table));else bank[1+pick(bank.length-1)]=Int32Array.from(table);}
}
const report={seed,roundLimit,seconds,rounds,attempts,accepted,known:known.size,trials,timeouts,wins,milliseconds:Date.now()-start};
fs.writeFileSync(path.join(root,'zf-walk-'+seed+'.json'),JSON.stringify(report,null,2));console.log(report);

