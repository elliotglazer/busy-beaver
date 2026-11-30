import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {rules} from './rules.mjs';
import {tags,bits} from './schema.mjs';
import {foldPartial} from '../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/research/partial.mjs';
const donor=new URL('../../kp-fused-20261128/fusecal.mjs',import.meta.url);
const original=fs.readFileSync(donor,'utf8');
// Reuse the original physical coverage checks with the new VM as its only different input.
const adapted=original.replace(/from '([^']+)'/g,(full,name)=>{
  if(name.startsWith('node:'))return full;
  return 'from '+JSON.stringify(new URL(name,name==='./schema.mjs'?import.meta.url:donor).href);
});
const {machine,mask,vm,emits,returns,core,startup}=await import('data:text/javascript;base64,'+Buffer.from(adapted).toString('base64'));
const t=machine.table,n=t.length/2,sha=x=>createHash('sha256').update(x).digest('hex');
let best=null;
for(let seed=0;seed<32;seed++){
  const p=Array.from({length:n+1},(_,i)=>i);
  let s=seed;
  const random=()=>{s=(Math.imul(1664525,s)+1013904223)>>>0;return s/2**32;};
  if(seed)for(let j=0;j<(seed%3===0?n:seed%3===1?16:128);j++){
    const i=1+Math.floor(random()*(n-1)),k=1+Math.floor(random()*(n-1));
    [p[i],p[k]]=[p[k],p[i]];
  }
  const renamed=new Int32Array(t.length),valid=new Uint8Array(mask.length);
  for(let i=0;i<t.length;i++){const j=2*p[i>>1]+(i&1); renamed[j]=4*p[t[i]>>>2]+(t[i]&3); valid[j]=mask[i];}
  const folded=foldPartial(renamed,valid,true);
  if(!best||folded.table.length<best.table.length)best={...folded,map:p.slice(0,n).map(q=>folded.remap[q]),seed};
}
const final=best.table.length/2,mark=q=>q===n?final:best.map[q];
let haltEdges=0,checked=0;
for(let i=0;i<t.length;i++)if(mask[i]){
  const row=best.table[2*mark(i>>1)+(i&1)];
  if(row!==4*mark(t[i]>>>2)+(t[i]&3)) throw Error('fold does not commute');
  if((row>>>2)===final)haltEdges++;
  checked++;
}
if(mark(0)!==0||haltEdges!==1)throw Error('start or halt');
const txt=Array.from(best.table,(a,j)=>[j>>1,j&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const spec=rules(process.env.KP_VARIANT);
const receipt={variant:process.env.KP_VARIANT??'serial-diagonal',phrases:Number(process.env.KP_PHRASES??1),flip:Number(process.env.KP_FLIP??5),rules:spec.rules.length,states:final,rows:final*2,sha256:sha(txt),raw:n,seed:best.seed,emits,returns,core,checked,haltEdges,startupMoves:startup.steps,startupHead:startup.head,startupTarget:machine.bodyOffset,startupLeftOnes:startup.onesLeft,romBits:vm.records.join('').length,initialSymbols:vm.initial.length};
console.log(JSON.stringify(receipt));
if(process.argv.includes('--save')){
  const destination=process.env.KP_VARIANT&&process.env.KP_VARIANT!=='serial-diagonal'?'variants/'+process.env.KP_VARIANT+'/':'./';
  if(!/^(?:\.\/|variants\/[a-z0-9-]+\/)$/.test(destination))throw Error('Invalid variant folder');
  fs.mkdirSync(new URL(destination,import.meta.url),{recursive:true});
  const write=(f,body)=>fs.writeFileSync(new URL(destination+f,import.meta.url),body);
  write('machine.tm',txt);write('receipt.json',JSON.stringify(receipt,null,2)+'\n');
  write('rules.json',JSON.stringify(spec,null,2)+'\n');
  write('program.json',JSON.stringify({tags,goal:bits(spec.goal),codes:vm.codes,records:vm.records,initial:vm.initial,program:vm.program,stacks:vm.stacks,order:vm.order,start:vm.start,dispatch:vm.dispatch,reject:vm.reject,select:vm.select}));
  write('covered.bin',mask);write('raw.json',JSON.stringify(Array.from(t)));write('fold.json',JSON.stringify(best.map));
}
