import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

const source=process.argv[2], initial=process.argv[3], trials=Number(process.argv[4]||5000);
let seed=Number(process.argv[5]||75093);
const prefix=process.argv[6]||'winner';
const read=p=>JSON.parse(fs.readFileSync(p));
const raw=read(path.join(source,'raw.json'));
const mask=fs.readFileSync(path.join(source,'mask.bin'));
const rawHash=createHash('sha256').update(JSON.stringify(raw)).digest('hex');
const maskHash=createHash('sha256').update(mask).digest('hex');
const n=raw.length/2, width=n+1;
const live=Array.from({length:n},(_,i)=>i).filter(i=>mask[i*2]||mask[i*2+1]);
function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
function shuffle(xs){for(let i=xs.length-1;i>0;i--){const j=Math.floor(rnd()*(i+1));[xs[i],xs[j]]=[xs[j],xs[i]];}return xs;}
const admissible=new Uint8Array(width*width);
for(let a of live)for(let b of live)admissible[a*width+b]=1;
admissible[n*width+n]=1;
let edges=[];
for(let i=0;i<live.length;i++)for(let j=i+1;j<live.length;j++)edges.push(live[i]*width+live[j]);
while(true){
 const next=[];
 for(const edge of edges){const a=(edge/width)|0,b=edge%width;let compatible=true;
  for(let bit=0;bit<2;bit++){const i=2*a+bit,j=2*b+bit;if(!mask[i]||!mask[j])continue;
   const x=raw[i],y=raw[j];if((x&3)!==(y&3)||!admissible[(x>>>2)*width+(y>>>2)]){compatible=false;break;}}
  if(compatible)next.push(edge);else{admissible[edge]=0;admissible[b*width+a]=0;}
 }
 if(next.length===edges.length)break;edges=next;
}
const neighbor=Array.from({length:n},()=>[]);
for(const e of edges){const a=(e/width)|0,b=e%width;neighbor[a].push(b);neighbor[b].push(a);}
let best=read(initial);
if(fs.existsSync(prefix+'.json')){const prior=read(prefix+'.json');if(prior.rawSHA256===rawHash&&prior.size<best.size)best=prior;}
let current=best, previous=best;
console.log('baseline',best.size,'raw',n,'live',live.length,'admissible pairs',edges.length);
for(let trial=0;trial<trials;trial++){
 if(trial%120===0)current=best;
 const parent=Int32Array.from({length:width},(_,i)=>i);
 const mass=new Uint16Array(width).fill(1);
 const row=Int32Array.from(raw,(x,i)=>mask[i]?x:-1);
 const find=a=>{while(a!==parent[a])a=parent[a];return a;};
 const undo=[],todo=[];
 function merge(a,b,commit){
  undo.length=0;todo.length=0;todo.push(a,b);let ok=true;
  while(todo.length){b=find(todo.pop());a=find(todo.pop());if(a===b)continue;
   if(!admissible[a*width+b]){ok=false;break;}
   if(mass[a]<mass[b])[a,b]=[b,a];
   const x=row[a*2],y=row[a*2+1],u=row[b*2],v=row[b*2+1];
   if((x>=0&&u>=0&&((x^u)&3))||(y>=0&&v>=0&&((y^v)&3))){ok=false;break;}
   undo.push(b,a,mass[a],x,y);mass[a]+=mass[b];parent[b]=a;
   if(x<0)row[a*2]=u;else if(u>=0)todo.push(x>>>2,u>>>2);
   if(y<0)row[a*2+1]=v;else if(v>=0)todo.push(y>>>2,v>>>2);
  }
  const gain=ok?undo.length/5:0;
  if(!ok||!commit)while(undo.length){const y=undo.pop(),x=undo.pop(),m=undo.pop(),a=undo.pop(),b=undo.pop();row[a*2]=x;row[a*2+1]=y;mass[a]=m;parent[b]=b;}
  return gain;
 }
 const groups=Array.from({length:current.size},()=>[]);
 for(const a of live)groups[current.map[a]].push(a);
 const rate=[.025,.065,.16,.3,.45,.09][trial%6];
 for(const group of groups)if(group.length>1&&rnd()>=rate)for(let i=1;i<group.length;i++)if(find(group[0])!==find(group[i]))assert(merge(group[0],group[i],true));
 let proposals=[];
 for(const a of live)if(parent[a]===a)for(const b of neighbor[a])if(b>a&&parent[b]===b){const gain=merge(a,b,false);if(gain)proposals.push([a,b,gain]);}
 shuffle(proposals);
 const power=rnd()*2;
 proposals=proposals.map(([a,b,gain])=>[a,b,gain**power*(0.2+rnd())]).sort((a,b)=>b[2]-a[2]);
 for(const [a,b] of proposals)merge(a,b,true);
 const numbered=new Map();
 const remap=new Int32Array(n).fill(-1);
 for(const a of live){const root=find(a);if(!numbered.has(root))numbered.set(root,numbered.size);remap[a]=numbered.get(root);}
 const size=numbered.size,map=Array.from(remap);
 if(size<best.size){
  const lines=[];
  for(const [root,id] of numbered)for(let bit=0;bit<2;bit++){const x=row[root*2+bit];
   const t=x<0?id:(x>>>2)===n?size:remap[x>>>2];assert(t>=0);
   lines.push([id,bit,x<0?bit:x&1,x<0||x&2?'R':'L',t].join(' '));}
  const data=lines.join('\n')+'\n';
  best={size,raw:n,map,sha256:createHash('sha256').update(data).digest('hex'),rawSHA256:rawHash,maskSHA256:maskHash,trial,seed};
  fs.writeFileSync(prefix+'.tm',data);
  fs.writeFileSync(prefix+'.json',JSON.stringify(best));
  current=best;previous=best;console.log('improved',trial,size,best.sha256);
 } else if(size<=best.size+2 && (size<=current.size||rnd()<.025)){previous=current;current={size,map};}
 else if(rnd()<.02)current=previous;
 if(trial%500===0)console.log('trial',trial,'best',best.size,'current',current.size);
}
