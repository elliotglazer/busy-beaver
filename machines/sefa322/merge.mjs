import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const raw=Int32Array.from(readFileSync(new URL('original.tm',import.meta.url),'ascii').trim().split('\n').map(line=>{const [q,b,w,d,t]=line.trim().split(' ');return 4*(+t)+2*(d==='R')+(+w);}));
const mask=readFileSync(new URL('mask.bin',import.meta.url));
const random=seed=>()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)/4294967296;};
function initial(mode){
 const n=raw.length/2,m=n,map=Array.from({length:n},(_,q)=>(mask[2*q]||mask[2*q+1])?q:-1),rows=Array.from({length:n},()=>[-1,-1]);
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

export {solve,raw,mask};
if(process.argv[2]==='search'){
 let best=361;
 for(let seed=0;seed<Number(process.argv[3]??200);seed++){
  const q=solve('raw',seed);if(q.stats.states>=best)continue;
  best=q.stats.states;const literal=Array.from(q.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
  writeFileSync('sefa'+best+'.tm',literal);writeFileSync('map'+best+'.json',JSON.stringify(q.remap));
  const stats={...q.stats,sha256:createHash('sha256').update(literal).digest('hex')};
  console.log(JSON.stringify(stats));writeFileSync('winner.json',JSON.stringify(stats));
 }
}
