import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
const root=path.dirname(fileURLToPath(import.meta.url));
const stash=new Map();
const load=k=>stash.get(k), store=(k,v)=>stash.set(k,v), text=v=>console.log(JSON.stringify(v));
const raw=fs.readFileSync(path.join(root,'zf192.tm'),'utf8');
const table=Array.from({length:192},()=>[]);
for(const line of raw.trim().split(/\r?\n/)){const [q,b,w,d,n]=line.trim().split(/\s+/);table[+q][+b]={q:+q,b:+b,w:+w,d:d==='L'?-1:1,n:+n};}
store('zf192-tm',table);store('zf192-source',JSON.parse(fs.readFileSync(path.join(root,'source.json'),'utf8')));

const tm=load("zf192-tm"), source=load("zf192-source");
const chainI=[79,59,42,26,67,69,49,52,33,89,102], chainD=[118,106,91,74,56,70,51,36,50,66,103];
function windowFor(p){const t=Array(47).fill(1);t[39]=0;t[46]=0;for(let k=0;k<p.length;k++)t[38-k]=p[k]==="1"?0:1;return t;}
function runWindow(c, aliasA=-1,aliasB=-1,mask=0,collect=false){
 let t=c.t.slice(),q=c.q===aliasB?aliasA:c.q,h=c.h;const seen=new Set(),arms=new Set();
 for(let n=0;n<=201;n++){
  if(n>0||!c.force){if((c.stop==="gate"&&h===0)||(c.stop==="root"&&q===157&&h===38)||(c.stop==="halt"&&q===192))return {q,h,t,steps:n,states:[...seen],arms:[...arms]};}
  if(n===201||h<0||h>46||q===192)return null;
  if(collect){seen.add(q);arms.add(q*2+t[h]);}
  let r=q===aliasA?tm[(mask>>t[h])&1?aliasB:aliasA][t[h]]:tm[q][t[h]];
  t[h]=r.w;h+=r.d;q=r.n===aliasB?aliasA:r.n;
 }return null;
}
function sameOut(a,b){return !!a&&a.q===b.q&&a.h===b.h&&a.t.every((v,i)=>v===b.t[i]);}


const cases=[],bad=[],removed=new Set(source.removed);
function add(c){const out=runWindow(c,-1,-1,0,true);if(!out)throw Error('No exit: '+JSON.stringify(c));c.out=out;cases.push(c);return out;}
for(let i=0;i<source.sites.length;i++){
 if(removed.has(i))continue;
 const t=windowFor(source.sites[i][0]),cfg=source.cfg[i];
 const out=add({site:i,t,q:157,h:38,force:true,stop:cfg[0]==='jump'?'root':cfg[0]==='halt'?'halt':'gate',kind:'entry'});
 if(cfg[0]==='jump'&&!out.t.every((v,j)=>v===windowFor(source.sites[cfg[1]][0])[j]))throw Error('Jump frame '+i);
 if(cfg[0]==='inc'||cfg[0]==='dec'){
 const chain=cfg[0]==='inc'?chainI:chainD;if(out.q!==chain[cfg[1]+2])throw Error('Selector '+i);
 for(const [q,k]of cfg[0]==='inc'?[[117,cfg[2]]]:[[129,cfg[2]],[117,cfg[3]]]){
 const tt=out.t.slice();tt[0]=1;const ret=add({site:i,t:tt,q,h:1,force:false,stop:'root',kind:'return'+q});
 if(!ret.t.every((v,j)=>v===windowFor(source.sites[k][0])[j]))throw Error('Return frame '+i);
 }
 }
}
const protectedStates=new Set([0,79,96,111,118,124,125,134,117,129,157,...chainI,...chainD]);
const states=Array.from({length:192},(_,i)=>i).filter(i=>!protectedStates.has(i));
const byState=Array.from({length:192},()=>[]),byArm=Array.from({length:384},()=>[]);
cases.forEach((c,i)=>{for(const q of c.out.states)byState[q].push(i);for(const a of c.out.arms)byArm[a].push(i);});
const results={commit:'88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc',baseline:{cases:cases.length,maxSteps:Math.max(...cases.map(c=>c.out.steps)),usedArms:new Set(cases.flatMap(c=>c.out.arms)).size},searches:[]};
let tested=0,runs=0,survivors=[];
for(let x=0;x<states.length;x++)for(let y=x+1;y<states.length;y++){
 const a=states[x],b=states[y],ids=[...new Set([...byState[a],...byState[b]])];
 for(let mask=0;mask<4;mask++){tested++;let ok=true;for(const i of ids){runs++;if(!sameOut(runWindow(cases[i],a,b,mask),cases[i].out)){ok=false;break;}}if(ok)survivors.push({a,b,mask});}
}
results.searches.push({name:'pair merges selecting original rows',tested,runs,survivors});text(results.searches.at(-1));
tested=0;runs=0;survivors=[];
for(const a of protectedStates)for(const b of states){tested++;let ok=true;for(const i of byState[b]){runs++;if(!sameOut(runWindow(cases[i],a,b,0),cases[i].out)){ok=false;break;}}if(ok)survivors.push({a,b});}
results.searches.push({name:'absorption into unchanged protected state',tested,runs,survivors});text(results.searches.at(-1));
tested=0;runs=0;survivors=[];let pairs=0;
for(let x=0;x<states.length;x++)for(let y=x+1;y<states.length;y++){
 const a=states[x],b=states[y],common=[];
 for(let bit=0;bit<2;bit++){const u=tm[a][bit],v=tm[b][bit];if(u.w===v.w&&u.d===v.d&&u.n===v.n)common.push(bit);}
 if(common.length!==1)continue;pairs++;
 const d=1-common[0],ids=[...new Set([...byArm[a*2+d],...byArm[b*2+d]])],orig=tm[a][d];
 try{for(let w=0;w<2;w++)for(const dir of [-1,1])for(let next=0;next<192;next++){
 if(next===b)continue;tested++;tm[a][d]={q:a,b:d,w,d:dir,n:next};let ok=true;
 for(const i of ids){runs++;if(!sameOut(runWindow(cases[i],a,b,0),cases[i].out)){ok=false;break;}}
 if(ok)survivors.push({a,b,bit:d,w,dir,next});
 }}finally{tm[a][d]=orig;}
}
results.searches.push({name:'one common row, arbitrary replacement of the other row',pairs,tested,runs,survivors});text(results.searches.at(-1));
let tape=new Set(),q=0,h=0;for(let n=0;n<44181;n++){const r=tm[q][tape.has(h)?1:0];if(r.w)tape.add(h);else tape.delete(h);h+=r.d;q=r.n;}
let left=0n,right=0n;for(const x of tape){if(x<h)left|=1n<<BigInt(h-1-x);else right|=1n<<BigInt(x-h);}
results.startup={steps:44181,state:q,head:h,ones:tape.size,left:'0x'+left.toString(16),right:'0x'+right.toString(16),matches:q===157&&left===0x2aaab9fffffffffffffffffffffn&&right===0x1f9b7bfefddffff9b27e6dede7e70fcn};
results.inputs=Object.fromEntries(['zf192.tm','source.json'].map(f=>[f,createHash('sha256').update(fs.readFileSync(path.join(root,f))).digest('hex')]));
fs.writeFileSync(path.join(root,'replay-results.json'),JSON.stringify(results,null,2)+'\n');text(results);
