import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {makeRomProgram,reorder,frequencyOrder,blockLoader} from '../z-champion-20261127/stored.mjs';
import {headerMachine} from '../z-champion-20261127/research/header.mjs';
import {build} from './codec.mjs';
import {cover} from '../z-champion-20261127/research/partial.mjs';
import {checkGlue,badGlue} from '../z-champion-20261127/research/check-glue.mjs';
const root=new URL('.',import.meta.url),read=name=>readFileSync(new URL(name,root)),json=name=>JSON.parse(read(name));
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
const efa=process.argv.includes('--efa'),old=process.argv.includes('--1753'),tag=efa?'efa':'z';
const reportTag=old?'z1753':tag;
const trial=old?json('../z-optimizer3-20261127/raw-search.json').winner:json(tag+'-trials.json').winner;
const opts=old?{pooled:true,m:1,dictionary:[],flat:false,rawMinimum:64}:{...trial.option,rawMinimum:trial.option.rawMinimum??Infinity};
const mapPath=old?'../z-optimizer3-20261127/raw-certificate.json':tag+'-map.json',filePath=(old?'../z-optimizer3-20261127/':'')+trial.filename;
const specPath=efa?'../efa-champion-20261127/rom/spec.json':'../z-champion-20261127/rules.json';
const pins={};for(const name of ['codec.mjs','semantic.mjs','research.mjs',specPath,mapPath,filePath,'../z-champion-20261127/research/header.mjs'])pins[name]=sha(read(name));
const c=json(mapPath),prog=build(json(specPath),opts.m,opts);
const vm=reorder(prog,frequencyOrder(prog)),h=headerMachine(vm,'group','decode'),machine=blockLoader(h.table,vm.initial,c.width),o=machine.offset,n=machine.table.length/2;
const literal=read(filePath).toString('ascii'),lines=literal.trimEnd().split('\n'),final=lines.length/2;
if(!literal.endsWith('\n')||Number.isInteger(final)===false||c.raw!==n||c.final!==final||sha(read(filePath))!==trial.sha256)throw Error('bounds');
const tab=lines.map((l,i)=>{const m=l.match(/^(\d+) ([01]) ([01]) ([LR]) (\d+)$/);
 if(!m||Number(m[1])!==Math.floor(i/2)||Number(m[2])!==i%2||Number(m[5])>final)throw Error('bad row');
 return 4*Number(m[5])+2*Number(m[4]==='R')+Number(m[3]);});
if(c.map.length!==n||c.map[0]!==0)throw Error('map domain');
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
const startup=runner(new Set(),0,0,'startup');
steps(startup,machine.steps);
const home=startup.p,initial=vm.initial.flatMap(bit=>[bit>>1,bit&1]);
assert(startup.q===o&&initial.every((x,j)=>x===+startup.tape.has(home+j))&&
 !startup.tape.has(home-1)&&!startup.tape.has(home-2)&&[...startup.tape].every(j=>j<home+initial.length),'blank postcondition');
steps(startup,2);assert(startup.q===o+h.entry[vm.start]&&startup.p===home-2,'boot postcondition');
function localScratch(v){return new Set(Array.from({length:h.width},(_,i)=>((v>>i)&1)?-3-i:null).filter(x=>x!==null));}
function same(a,b){return a.size===b.size&&[...a].every(x=>b.has(x));}
const W=h.width;let emits=0,returns=0,core=0;
for(const [addr,q] of h.addresses.entries()){
 const row=vm.program[q],push=row[0]==='push',g='home:'+(push?'push'+row[2]:'pop')+':'+row[1];
 const expected=localScratch(addr),site=o+h.body[3*h.wide.ids.get(g)];
 for(let v=0;v<2**W;v++){const r=steps(runner(localScratch(v),o+h.entry[q],-2,'emit',[-W-2,0]),2*W+2);
   assert(r.q===site&&r.p===0&&same(r.tape,expected),'emit');emits++;}
 for(let v=0;v<(push?1:3);v++){
   const rawTarget=push?row[3]:row[2+v];
   const destination=rawTarget==='HALT'?n:o+h.entry[rawTarget],site=o+h.body[3*h.wide.ids.get('done:'+v)];
   const r=steps(runner(new Set(expected),site,0,'return',[-W-2,0]),2*W+2);
   assert(r.q===destination&&r.p===-2&&same(r.tape,expected),'return');returns++;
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
assert(seenClasses.size===final&&halting.size===1,'incomplete image or halt count');
const mask=Uint8Array.from({length:machine.table.length},(_,i)=>Number(seen.has(i)));
const ref=cover(vm,h,c.width).mask;if(Buffer.compare(mask,ref)!==0)throw Error('different raw row sets');
writeFileSync(new URL(reportTag+'-independent-mask.bin',import.meta.url),mask);
const report={pins,home,opcodes:prog.codes,fullGlue:checkGlue(vm,h),negative:badGlue(vm,h),sameMask:true,maskSHA256:sha(mask),vm:vm.program.length,stacks:vm.stacks,raw:n,final,startup:machine.steps,emits,returns,core,
marked:seen.size,image:seenClasses.size,haltRows:halting.size,phaseRows:Object.fromEntries(Object.entries(phaseRows).map(([k,v])=>[k,v.size]))};
console.log(JSON.stringify(report));writeFileSync(new URL(reportTag+'-physical.json',import.meta.url),JSON.stringify(report,null,2)+'\n');
