// Replays a covering family of literal histories, then checks the finite
// congruence equations only on rows reached by that family.
import { blockLoader } from '../rom/stored.mjs';
function cover(vm,b,width) {
 const loader=blockLoader(b.table,vm.initial,width),table=loader.table,mask=new Uint8Array(table.length),o=loader.offset;
 const left=-b.width-2,halt=table.length/2;
 function simulate(q,p,ones,n) {
   for(let j=0;j<n;j++){if(q===halt)throw Error('early halt in cover');
     const i=2*q+Number(ones.has(p));mask[i]=1;const a=table[i];
     if(a&1)ones.add(p);else ones.delete(p);p+=a&2?1:-1;q=a>>>2;}
   return {q,p};
 }
 const blank=new Set(),boot=simulate(0,0,blank,loader.steps);
 if(boot.q!==o)throw Error('startup mismatched');
 const first=simulate(boot.q,boot.p,blank,2);
 if(first.q!==o+b.entry[vm.start]||first.p!==boot.p-2)throw Error('boot mismatched');
 const done=r=>b.body[3*b.wide.ids.get('done:'+r)]+o, k=b.width;
 let emissions=0,returns=0,wideCases=0;
 for(let n=0;n<b.addresses.length;n++){
   const i=b.addresses[n],row=vm.program[i],g=row[0]==='pop'?'pop':'push'+row[2];
   const group=o+b.body[3*b.wide.ids.get('home:'+g+':'+row[1])];
   for(let v=0;v<2**k;v++){
     const bits=new Set();for(let j=0;j<k;j++)if(v&(1<<j))bits.add(-3-j);
     const z=simulate(o+b.entry[i],-2,bits,2*k+2);
     if(z.q!==group||z.p!==0||bits.has(0)||bits.has(-1)||bits.has(-2)||
       bits.size!==n.toString(2).replace(/0/g,'').length||
       Array.from({length:k},(_,j)=>Number(bits.has(-3-j))).some((v,j)=>v!==((n>>j)&1)))
       throw Error('bad emission coverage');
     emissions++;
   }
   for(let r=0;r<(row[0]==='pop'?3:1);r++){
     const bits=new Set();for(let j=0;j<k;j++)if(n&(1<<j))bits.add(-3-j);
     const z=simulate(done(r),0,bits,2*k+2),t=row[0]==='pop'?row[2+r]:row[3];
     if(z.q!==(t==='HALT'?halt:o+b.entry[t])||z.p!==-2)throw Error('bad return coverage');
     returns++;
   }
 }
 for(let q=0;q<b.wide.states.length;q++){
   const kind=b.wide.metadata[q][0];
   if(kind==='trap'||kind==='done')continue;
   for(let s=0;s<4;s++){
     if((kind==='home'&&s!==1)||(kind==='seek'&&s===0))continue;
     const [w,d,t]=b.wide.states[q][s],next=3*t;
     for(let ctx=0;ctx<4;ctx++) {
       const input=(ctx&1)|((s>>1)<<1)|((s&1)<<2)|((ctx>>1)<<3);
       let bits=input,p=1,v=3*q,steps=0;
       do {
         if(++steps>4||p<0||p>3)throw Error('core read outside bounded window');
         const symbol=(bits>>p)&1, act=b.binary.table[2*v+symbol],global=2*(o+b.body[v])+symbol;
         if((act%4)!==(table[global]%4)||o+b.body[act>>>2]!==table[global]>>>2)throw Error('wrong projected action');
         mask[global]=1;bits=bits&~(1<<p)|(act&1)<<p;p+=act&2?1:-1;v=act>>>2;
       }while(p!==1+2*d||v!==next);
       if(bits!==((input&~6)|((w>>1)<<1)|((w&1)<<2)))throw Error('bad core coverage');
       wideCases++;
     }
   }
 }
 return {table,mask,loader,stats:{emissions,returns,wideCases,marked:mask.reduce((x,y)=>x+y,0),left}};
}
function foldPartial(table,mask,reverse=false) {
 const n=table.length/2,live=Array.from({length:n},(_,i)=>i).filter(q=>mask[2*q]||mask[2*q+1]);
 let remap=Array(n).fill(-1);live.forEach((q,i)=>remap[q]=i);
 let rows=live.map(q=>[0,1].map(b=>{
    if(!mask[2*q+b])return -1;const a=table[2*q+b],t=a>>>2;
    if(t!==n&&remap[t]<0)throw Error('marked row points outside coverage');
    return 4*(t===n?live.length:remap[t])+a%4;
 }));
 let rounds=0;
 for(;;){
  const out=[],to=Array(rows.length).fill(-1),both=new Map(),by=[new Map(),new Map()],singles=[[],[]];
  function add(r){const g=out.length;out.push(r.slice());
   for(let b=0;b<2;b++)if(r[b]>=0&&!by[b].has(r[b]))by[b].set(r[b],g);return g;}
  const order=Array.from({length:rows.length},(_,i)=>i);if(reverse)order.reverse();
  for(const q of order){const r=rows[q];
   if(r[0]<0||r[1]<0){singles[r[0]<0?1:0].push(q);continue}
   const key=r.join(':');if(!both.has(key))both.set(key,add(r));to[q]=both.get(key);}
  for(let b=0;b<2;b++)for(const q of singles[b]){
   const a=rows[q][b];if(by[b].has(a)){to[q]=by[b].get(a);continue}
   const match=out.findIndex(r=>r[b]<0);
   if(match<0){to[q]=add(rows[q]);continue}
   out[match][b]=a;by[b].set(a,match);to[q]=match;
  }
  rounds++;
  const newRows=out.map(r=>r.map(a=>a<0?-1:4*((a>>>2)===rows.length?out.length:to[a>>>2])+a%4));
  remap=remap.map(g=>g<0?-1:to[g]);if(out.length===rows.length){rows=newRows;break}rows=newRows;
 }
 // Renumber the unique blank start to zero. Fill unobserved rows with
 // a nonhalting preserving right-moving self-loop.
 const start=remap[0],swap=q=>q===start?0:q===0?start:q, size=rows.length,out=new Int32Array(2*size);
 for(let q=0;q<size;q++)for(let b=0;b<2;b++){const a=rows[q][b],g=swap(q);
    out[2*g+b]=a<0?4*g+2+b:4*swap(a>>>2)+a%4;}
 remap=remap.map(q=>q<0?-1:swap(q));
 for(let i=0;i<table.length;i++)if(mask[i]){const z=table[i],target=z>>>2;
    if(out[2*remap[i>>1]+(i%2)]!==4*(target===n?size:remap[target])+z%4)throw Error('partial congruence failed');}
 return {table:out,remap,rounds};
}
export { cover,foldPartial };

