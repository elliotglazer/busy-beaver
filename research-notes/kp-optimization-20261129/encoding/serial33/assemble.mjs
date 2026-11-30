import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {foldPartial} from '../../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/research/partial.mjs';
import {makeVM,getCodes} from './codec.mjs';
const here=new URL('.',import.meta.url), old=new URL('../../../kp-fused-20261128/',here);
const path=n=>new URL(n,here);
const picks=fs.existsSync(path('screen.json'))?JSON.parse(fs.readFileSync(path('screen.json'))):[{codes:getCodes(0),m:1,flip:5,width:8}];
const source=fs.readFileSync(new URL('fusecal.mjs',old),'utf8');
const hash=x=>createHash('sha256').update(x).digest('hex');
for(const key of process.argv.slice(2).length?process.argv.slice(2).map(Number):[0]){
 const opt=picks[key], vm=makeVM(opt.codes,opt.m,opt.flip);
 globalThis.__kpCompressedVM=vm;
 const text=source.replace("import {makeVM} from './schema.mjs';","const makeVM=()=>globalThis.__kpCompressedVM;")
   .replaceAll(/from '([.][^']+)'/g,(_,rel)=>"from '"+new URL(rel,old).href+"'")
   .replace('vm.initial,8','vm.initial,'+opt.width);
 const uri='data:text/javascript;base64,'+Buffer.from(text).toString('base64')+'#'+key;
 const {machine,mask,emits,returns,core,startup}=await import(uri);
 const raw=machine.table,n=raw.length/2;
 let best=Infinity,winner;
 for(let seed=0;seed<32;seed++){
   let rng=seed,rand=k=>(rng=(Math.imul(rng,1664525)+1013904223)>>>0)%k;
   const p=Array.from({length:n+1},(_,i)=>i);
   if(seed)for(let j=0;j<(seed%2?n:48);j++){const a=1+rand(n-1),b=1+rand(n-1);[p[a],p[b]]=[p[b],p[a]];}
   const t=new Int32Array(raw.length),m=new Uint8Array(mask.length);
   for(let i=0;i<raw.length;i++){const j=2*p[i>>1]+(i&1);t[j]=4*p[raw[i]>>2]+(raw[i]&3);m[j]=mask[i];}
   const r=foldPartial(t,m,true),size=r.table.length/2;
   if(size<best){best=size;winner={seed,map:p.slice(0,n).map(q=>r.remap[q]),out:r.table};}
 }
 console.log(JSON.stringify({key,states:best,rom:vm.records.join('').length,vm:vm.program.length,raw:n}));
 const prev=fs.existsSync(path('candidate.json'))?JSON.parse(fs.readFileSync(path('candidate.json'))).size:Infinity;
 if(best>=prev)continue;
 const literal=Array.from(winner.out,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>2].join(' ')).join('\n')+'\n';
 fs.writeFileSync(path('candidate.tm'),literal);
 fs.writeFileSync(path('candidate.json'),JSON.stringify({size:best,sha256:hash(literal),map:winner.map,seed:winner.seed,opt,maskHash:hash(mask)}));
 fs.writeFileSync(path('raw.json'),JSON.stringify(Array.from(raw)));fs.writeFileSync(path('mask.bin'),mask);
 fs.writeFileSync(path('coverage.json'),JSON.stringify({entry:machine.bodyOffset,steps:startup.steps,head:startup.head,left:startup.onesLeft,emits,returns,core}));
 const {goal,codes,records,initial,program,stacks,order,start,dispatch,reject,select,constructorCodes}=vm;
 fs.writeFileSync(path('program.json'),JSON.stringify({goal,codes,records,initial,program,stacks,order,start,dispatch,reject,select,constructorCodes}));
}
