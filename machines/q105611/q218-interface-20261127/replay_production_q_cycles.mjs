// Replay complete printed Q-table phases by verified finite-interval exits.
// Cache keys contain the entire interval contents, incoming control/head, and
// depth. A leaf executes exactly one printed binary transition.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const base=new URL('../q218-baseline-20261127/',import.meta.url);
const hash = b=>createHash('sha256').update(b).digest('hex');
function physical(name, wanted) {
  const raw=readFileSync(new URL(name,base));
  if(hash(raw)!==wanted)throw Error('wrong production bytes '+name);
  return raw;
}
const raw=physical('q_ordinary_search.tm','7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590');
const packed=JSON.parse(physical('q_ordinary_search.actions.json','b344ba2e3a7cb886e2373dd83ea0143434106b51a8a498563cf82cc8bddd94d2'));
const meta=JSON.parse(physical('q_ordinary_search.metadata.json','af8b3d0b68a7c79b398c8d68c5f5d5aa46dee4359243216c3d7eb190cf2d6cf6'));
const halt=meta.workingStates, phase=meta.canonical.control;
const lines=raw.toString().trimEnd().split(/\r?\n/);
if(lines.length!==2*halt || packed.length!==lines.length)throw Error('table shape');
const tt=new Int32Array(lines.length);
for(let i=0;i<lines.length;i++){
  const [q,b,w,d,n]=lines[i].split(' ');
  const v=/^\d+$/.test(n)?Number(n):n==='H'||n==='HALT'?halt:NaN;
  if(Number(q)!==Math.floor(i/2)||Number(b)!==(i%2)||!['0','1'].includes(w)||
       !['L','R'].includes(d)||!Number.isInteger(v)||v>halt)throw Error('invalid row '+i);
  const a=4*v+(d==='R'?2:0)+Number(w);
  if(a!==packed[i])throw Error('printed/packed mismatch '+i);
  tt[i]=a;
}
const depth=17, start=-2048, span=2**depth;
const pairs=Array.from({length:depth+1},()=>[]);
const pairMap=Array.from({length:depth+1},()=>new Map());
const exits=Array.from({length:depth+1},()=>new Map());
const zero=[0];
let visits=0, cacheHits=0, leafCalls=0, entries=0;
// These finite caller budgets can only give an inconclusive run.
const workCap=100000000, cacheCap=65000, literalCap=1e13;
let evictions=0;
function join(level,a,b){
  const k=a+','+b,m=pairMap[level];
  if(!m.has(k)){m.set(k,pairs[level].length);pairs[level].push([a,b]);}
  return m.get(k);
}
for(let l=1;l<=depth;l++)zero.push(join(l,zero[l-1],zero[l-1]));
function run(level,id,q,pos){
  if(++visits>workCap)throw Error('replay work cap '+JSON.stringify({visits,entries,leafCalls,evictions,rows}));
  const key=id+','+q+','+pos,cache=exits[level],prior=cache.get(key);
  if(prior){cacheHits++;return prior;}
  let answer;
  if(!level){
    const a=tt[2*q+id];
    answer=[a&1,a>>>2,(a&2)?1:-1,1];leafCalls++;
  }else{
    let [a,b]=pairs[level][id], steps=0;
    const half=2**(level-1);
    do{
      const right=pos>=half,origin=right?half:0;
      const r=run(level-1,right?b:a,q,pos-origin);
      if(right)b=r[0];else a=r[0];
      q=r[1];pos=origin+r[2];steps+=r[3];
      if(steps>literalCap)throw Error('literal replay cap');
    }while(pos>=0 && pos<2*half && q!==phase && q!==halt);
    answer=[join(level,a,b),q,pos,steps];
  }
  entries++;
  // Large ever-changing intervals incur many distinct packet results. Keeping
  // only recent exact summaries changes runtime, never the represented step.
  if(level<=11){
    if(cache.size>=cacheCap){cache.clear();evictions++;}
    cache.set(key,answer);
  }
  return answer;
}
function ones(level,id,at,out){
  if(id===zero[level])return;
  if(!level){out.push(at);return;}
  const [a,b]=pairs[level][id];
  ones(level-1,a,at,out);ones(level-1,b,at+2**(level-1),out);
}
function expected(k){
  const c=meta.canonical,t=new Set(c.leftDebris);
  for(let j=0;j<c.headerWidth;j++)if((c.previousAddress>>j)&1)t.add(c.home-3-j);
  let pos=c.home;
  for(let slot=0;slot<=meta.stacks;slot++){
    t.add(pos+1);pos+=2;
    if(slot===c.candidateStack)for(let n=k;n;n=Math.floor(n/2)){
      t.add(pos);if(n%2)t.add(pos+1);pos+=2;
    }
  }
  return [...t].sort((a,b)=>a-b);
}
let id=zero[depth],q=0,pos=-start,time=0;
const rows=[];
for(let k=0;k<=4;k++){
  let since=0,controlEvents=0;
  do{
    const r=run(depth,id,q,pos);[id,q,pos]=r;time+=r[3];since+=r[3];
    if(pos<0||pos>=span||q===halt||time>literalCap)throw Error('unexpected escape or halt');
    if(q!==phase)throw Error('unmarked interior stop');
    controlEvents++;
    const cells=[];ones(depth,id,start,cells);
    if(pos+start===meta.canonical.head&&JSON.stringify(cells)===JSON.stringify(expected(k))){
      rows.push({candidate:k,elapsed:since,absoluteTime:time,ones:cells.length,controlEvents});break;
    }
    if(controlEvents>1000)throw Error('unmatched phase controls');
  }while(true);
}
if(rows[0].absoluteTime!==meta.canonical.loadedZeroInitializerSteps)throw Error('initializer time mismatch');
console.log(JSON.stringify({status:'PASS',tableSha256:hash(raw),workingStates:halt,printedRows:lines.length,
  blankToLoadedAndFourRejects:rows,totalLiteralSteps:time,intervalDepth:depth,absoluteWindow:[start,start+span-1],
  distinctExitPackets:entries,distinctLeavesComputed:leafCalls,cacheHits,evictions,packetQueries:visits,
  callerBudget:{workCap,cacheCap,literalCap}}));
