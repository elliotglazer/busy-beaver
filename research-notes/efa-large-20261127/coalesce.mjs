import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {makeVM} from './baseline1921/search.mjs';
import {headerMachine} from './baseline1921/backend/research/header.mjs';
import {denseLoader} from './baseline1921/loader.mjs';
import {foldPartial} from './baseline1921/backend/research/partial.mjs';
const dir=new URL('.',import.meta.url), rd=f=>readFileSync(new URL(f,dir)), save=(f,o)=>writeFileSync(new URL(f,dir),JSON.stringify(o,null,2)+'\n');
const sha=x=>createHash('sha256').update(x).digest('hex');
const vm=makeVM(256),h=headerMachine(vm,'group','decode'),cold=denseLoader(h.table,vm.initial,8),raw=cold.table, mask=new Uint8Array(rd('baseline1921/mask.bin'));
if(mask.length!==raw.length)throw Error('mask shape');
const old=JSON.parse(rd('baseline1921/receipt.json'));
const random=seed=>()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)/4294967296;};
function initial(mode){
 const n=raw.length/2, f=mode==='raw'?null:foldPartial(raw,mask,mode==='reverse');
 const map=f?f.remap:Array.from({length:n},(_,q)=>(mask[2*q]||mask[2*q+1])?q:-1);
 const m=f?f.table.length/2:n, rows=Array.from({length:m},()=>[-1,-1]);
 for(let i=0;i<raw.length;i++)if(mask[i]){const a=raw[i],q=map[i>>1],b=i&1,t=a>>>2,z=4*(t===n?m:map[t])+a%4;if(rows[q][b]>=0&&rows[q][b]!==z)throw Error('bad initial map');rows[q][b]=z;}
 return {map,rows};
}
function solve(mode,seed){
 const {map,rows}=initial(mode),n=rows.length, p=Int32Array.from({length:n+1},(_,i)=>i),sz=new Int32Array(n+1).fill(1),r=rows.map(x=>x.slice());r.push([-2,-2]);
 const root=q=>{while(p[q]!==q)q=p[q];return q;};
 let attempts=0,success=0,joins=0;
 function merge(x,y){
  const journal=[], todo=[[x,y]];
  function fail(){for(let i=journal.length-1;i>=0;i--){const [x,y,s,a,b]=journal[i];p[y]=y;sz[x]=s;r[x][0]=a;r[x][1]=b;}return false;}
  while(todo.length){let [a,b]=todo.pop();a=root(a);b=root(b);if(a===b)continue;if(a===n||b===n)return fail();
   for(let k=0;k<2;k++)if(r[a][k]>=0&&r[b][k]>=0&&(r[a][k]%4)!==(r[b][k]%4))return fail();
   if(sz[a]<sz[b])[a,b]=[b,a];journal.push([a,b,sz[a],r[a][0],r[a][1]]);p[b]=a;sz[a]+=sz[b];
   for(let k=0;k<2;k++){if(r[a][k]<0)r[a][k]=r[b][k];else if(r[b][k]>=0)todo.push([r[a][k]>>>2,r[b][k]>>>2]);}
  }
  joins+=journal.length;return true;
 }
 const rng=random(seed), order=Array.from({length:n},(_,q)=>q).filter(q=>rows[q].some(a=>a>=0));
 if(seed)for(let i=order.length-1;i>0;i--){const j=Math.floor(rng()*(i+1));[order[i],order[j]]=[order[j],order[i]];}else order.reverse();
 for(let ai=0;ai<order.length;ai++){
  const a=order[ai];if(root(a)!==a)continue;
  for(let bi=0;bi<ai;bi++){
   const b=root(order[bi]);if(root(a)===b)break;
   let ok=true;for(let k=0;k<2;k++)if(r[root(a)][k]>=0&&r[b][k]>=0&&r[root(a)][k]%4!==r[b][k]%4)ok=false;
   if(!ok)continue;attempts++;if(merge(a,b)){success++;break;}
  }
 }
 const roots=[...new Set(map.filter(q=>q>=0).map(root))], start=root(map[0]);roots.splice(roots.indexOf(start),1);roots.unshift(start);
 const index=new Map(roots.map((q,i)=>[q,i])), out=new Int32Array(2*roots.length), remap=map.map(q=>q<0?-1:index.get(root(q)));
 for(const [q,i] of index)for(let b=0;b<2;b++){const a=r[q][b];out[2*i+b]=a<0?4*i+2+b:4*((a>>>2)===n?roots.length:index.get(root(a>>>2)))+a%4;}
 for(let i=0;i<raw.length;i++)if(mask[i]){const a=raw[i],t=a>>>2;if(out[2*remap[i>>1]+(i&1)]!==4*(t===raw.length/2?roots.length:remap[t])+a%4)throw Error('congruence failed');}
 return {table:out,remap,stats:{mode,seed,states:roots.length,attempts,success,joins}};
}
let best=JSON.parse(rd('receipt.json')).winner.final;const trials=[];
const seeds=Array.from({length:Number(process.argv[2]??256)},(_,i)=>i);
for(const mode of ['raw'])for(const seed of seeds){const began=Date.now(),o=solve(mode,seed);trials.push({...o.stats,milliseconds:Date.now()-began});console.log(JSON.stringify(trials.at(-1)));
 if(o.stats.states<best){best=o.stats.states;const filename='efa'+best+'.tm',literal=Array.from(o.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';writeFileSync(new URL(filename,dir),literal);save('map.json',{entry:{...old.winner,final:best,quotient:o.stats},map:o.remap,filename});save('receipt.json',{filename,sha256:sha(literal),winner:{...old.winner,final:best,quotient:o.stats},rawSHA256:sha(Buffer.from(raw.buffer)),maskSHA256:sha(mask),trials});console.log(JSON.stringify({BEST:best,sha256:sha(literal)}));}
 save('fold-trials.json',trials);
}
