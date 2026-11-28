import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {makeRomProgram,reorder,frequencyOrder,blockLoader} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/stored.mjs';
import {headerMachine} from '../kp-z2-hulls-20261128/z2-membership/multicode/efa-fused-20261127/backend/research/fused.mjs';
import {makeVM} from './schema.mjs';
import {denseLoader,replay} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/loader.mjs';
const vm=makeVM(0,4),h=headerMachine(vm,'group','decode'),machine=denseLoader(h.table,vm.initial,8),o=machine.bodyOffset,n=machine.table.length/2;
const c={map:Array.from({length:n},(_,i)=>i)},final=n,tab=machine.table;
const seen=new Set(), seenClasses=new Set(),halting=new Set(),phaseRows={};
function projected(q){if(q===n)return final;const v=c.map[q];if(!Number.isInteger(v)||v<0||v>=final)throw Error('bad working image');return v;}
function runner(tape,q,p,phase,bounds=null){
 const phaseSet=phaseRows[phase]??=new Set();
 return {step(){if(q===n||(bounds&&(p<bounds[0]||p>bounds[1])))throw Error('premature halt or window escape');
   const b=+tape.has(p),key=2*q+b,a=machine.table[key];seen.add(key);seenClasses.add(projected(q));phaseSet.add(key);
   const row=tab[2*projected(q)+b],target=a>>>2;
   if(row!==4*projected(target)+a%4)throw Error('projected trace disagrees');
   if(target===n)halting.add(key);if(a%2)tape.add(p);else tape.delete(p);
   p+=a&2?1:-1;q=target;},get q(){return q},get p(){return p},tape};
}
function steps(r,n){for(let j=0;j<n;j++)r.step();return r;}
function assert(ok,why){if(!ok)throw Error(why);}
const startup=replay(machine);
 for(let i=0;i<startup.used.length;i++)if(startup.used[i])seen.add(i);
 const boot=runner(new Set(),o,0,'boot');steps(boot,2);
 assert(boot.q===o+h.entry[vm.start]&&boot.p===-2,'boot');
function localScratch(v){return new Set(Array.from({length:h.width},(_,i)=>((v>>i)&1)?-3-i:null).filter(x=>x!==null));}
function same(a,b){return a.size===b.size&&[...a].every(x=>b.has(x));}
const W=h.width;let emits=0,returns=0,core=0;
for(const [addr,q] of h.addresses.entries()){
 const row=vm.program[q],push=row[0]==='push',g='home:'+(push?'push'+row[2]:'pop')+':'+row[1];
 const expected=localScratch(addr),site=o+h.body[3*h.wide.ids.get(g)];
 const sources=h.addresses.flatMap((s,i)=>{const r=vm.program[s];return (r[0]==="push"?[r[3]]:r.slice(2,5)).includes(q)?[i]:[];});for(let v=0;v<2**W;v++){if(q!==vm.start&&!sources.includes(v))continue;
   const runStart=q===vm.start;
   const r=runStart?steps(runner(localScratch(v),o+h.entry[q],-2,'emit',[-W-2,0]),2*W+2):
   steps(runner(localScratch((v&~1)|(addr&1)),o+h.fused.get(h.entry[q])[2],-4,'emit',[-W-2,0]),2*W);
   if(runStart){const alt=steps(runner(localScratch((v&~1)|(addr&1)),o+h.fused.get(h.entry[q])[2],-4,'emit',[-W-2,0]),2*W);assert(alt.q===site&&alt.p===0&&same(alt.tape,expected),'start reentry');}
   assert(r.q===site&&r.p===0&&same(r.tape,expected),'emit');emits++;}
 for(let v=0;v<(push?1:3);v++){
   const rawTarget=push?row[3]:row[2+v];
   const destination=rawTarget==='HALT'?n:o+h.entry[rawTarget],site=o+h.body[3*h.wide.ids.get('done:'+v)];
   const r=steps(runner(new Set(expected),site,0,'return',[-W-2,0]),2*W+2);
   if(rawTarget==='HALT')assert(r.q===destination&&r.p===-2&&same(r.tape,expected),'halt return');
   else {const [low,dir,next]=h.fused.get(h.entry[rawTarget]),end=new Set(expected);if(low)end.add(-3);else end.delete(-3);
     assert(dir===-1&&r.q===o+next&&r.p===-4&&same(r.tape,end),'fused return');}
   returns++;
 }
}
for(let q=0;q<h.wide.states.length;q++){
 const kind=h.wide.metadata[q][0];const alphabet=kind==='trap'||kind==='done'?[]:kind==='home'?[1]:kind==='seek'?[1,2,3]:[0,1,2,3];
 for(const symbol of alphabet)for(let l=0;l<2;l++)for(let r=0;r<2;r++){
  const [w,d,next]=h.wide.states[q][symbol], bits=[l,symbol>>1,symbol%2,r];
  const set=a=>new Set(a.map((x,j)=>x?j-1:null).filter(x=>x!==null));
  const run=runner(set(bits),o+h.body[3*q],0,'core',[-1,2]);
  let steps=0;do{assert(steps++<4,'wide window length');run.step();}while(run.q!==o+h.body[3*next]||run.p!==2*d);
  assert(same(run.tape,set([l,w>>1,w%2,r])),'wide postcondition');core++;
 }
}
assert(halting.size===1,'halt count');
const mask=Uint8Array.from({length:machine.table.length},(_,i)=>Number(seen.has(i)));
export {machine,mask,vm,emits,returns,core,startup};
