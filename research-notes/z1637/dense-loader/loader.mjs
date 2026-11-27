import {blockLoader} from '../z1739-v4-20261127/frozen/stored.mjs';

function denseLoader(body,initial,width){
 const first=initial.findIndex(s=>s>=2),last=initial.findLastIndex(s=>s>=2);
 if(first<1||last===initial.length-1||initial.slice(first,last+1).some(x=>x<2)||
    [...initial.slice(0,first),...initial.slice(last+1)].some(x=>x!==1))throw Error('expected one nonempty bit stack');
 const payload=initial.slice(first,last+1).map(x=>x-2),suffix=initial.length-last-1;
 let run=0,max=0;for(const b of payload){run=b?0:run+1;max=Math.max(run,max);}
 const stop=max+1,source=[...Array(stop).fill(0),1,...payload,1,...Array(stop+2).fill(0)];
 if(source.length%2)source.push(0);
 const packed=[];for(let i=0;i<source.length;i+=2)packed.push(2*source[i]+source[i+1]);
 const rows=[],idx=new Map();
 function q(k){if(k==='BODY')return 'BODY';if(!idx.has(k)){idx.set(k,rows.length);rows.push(null);}return idx.get(k);}
 function put(k,z,o=z){const s=q(k);if(rows[s])throw Error('duplicate '+k);
  rows[s]=[z,o].map(([w,dr,t])=>[w,dr,q(t)]);}
 function keep(k,d,t){put(k,[0,d,t],[1,d,t]);}
 function walk(key,n,d,next){for(let j=0;j<n;j++)keep(key+j,d,j+1===n?next:key+(j+1));return n?key+'0':next;}
 q('boot');keep('boot',1,walk('prefix-skip-',stop,1,'scan0'));
 for(let i=0;i<stop;i++)put('scan'+i,[0,i+1===stop?-1:1,i+1===stop?walk('erase-seek-',stop-1,-1,'erase-tail'):'scan'+(i+1)],[1,1,'scan0']);
 put('erase-tail',[0,-1,'front']);
 if(stop<2)throw Error('zero marker too short for this implementation');
 put('front',[0,-1,'look1'],[0,1,'pad1']);
 for(let j=1;j<stop;j++){
   const yes=j+1===stop,blocked=walk('restore-'+j+'-',j-1,1,'take0');
   put('look'+j,[0,yes?1:-1,yes?walk('found-',stop+1,1,'prefix-last'):'look'+(j+1)],[1,1,blocked]);
 }
 put('take0',[0,1,'pad0']);
 for(const b of [0,1]){
  keep('pad'+b,1,'high'+b);put('high'+b,[1,1,'carry'+b]);
  put('carry'+b,[b,-1,'back-high'],[b,1,'old-low']);
 }
 put('old-low',[1,1,'carry0'],[1,1,'carry1']);
 put('back-high',[0,-1,'front'],[1,-1,'back-low']);keep('back-low',-1,'back-high');
 // The leading artificial data-one now occupies the last prefix-delimiter slot.
 put('prefix-last',[0,-1,first>1?'left-d0':'guard-low']);
 for(let i=0;i<2*(first-1);i++)put('left-d'+i,[i%2?0:1,-1,i===2*(first-1)-1?'guard-low':'left-d'+(i+1)]);
 put('guard-low',[0,-1,'guard-high']);put('guard-high',[0,1,'guard-cross']);keep('guard-cross',1,walk('skip-d-',2*first,1,'data-hi'));
 put('data-hi',[0,1,'right-d1'],[1,1,'data-lo']);keep('data-lo',1,'data-hi');
 for(let i=1;i<2*suffix;i++)put('right-d'+i,[i%2,1,i===2*suffix-1?'first-empty':'right-d'+(i+1)]);
 keep('first-empty',-1,'rev-low');
 put('rev-low',[0,-1,'test-high'],[1,-1,'cross-high']);
 keep('cross-high',-1,'rev-low');put('test-high',[0,1,'enter-home'],[1,-1,'rev-low']);keep('enter-home',1,'BODY');
 if(rows.some(x=>!x))throw Error('unbound converter label');
 const m=rows.length,composite=new Int32Array(2*m+body.length);
 for(let j=0;j<m;j++)for(let b=0;b<2;b++){const [w,d,t]=rows[j][b];composite[2*j+b]=4*(t==='BODY'?m:t)+(d===1?2:0)+w;}
 for(let j=0;j<body.length;j++)composite[2*m+j]=4*m+body[j];
 const cold=blockLoader(composite,packed,width);
 return {table:cold.table,bodyOffset:cold.offset+m,converter:m,printer:cold.offset,printerSteps:cold.steps,packedBits:source.length,stop,max,
  width,first,suffix,dataBits:payload.length,expected:initial.flatMap(s=>[s>>1,s%2])};
}

function replay(cold){
 const size=65536,bias=size/2,mem=new Uint8Array(size),used=new Uint8Array(cold.table.length);
 let q=0,p=bias,n=0;
 while(q!==cold.bodyOffset){
  if(q>cold.bodyOffset||p<0||p>=size||++n>200000000)throw Error('bad startup control/position at '+n+' q'+q+' p'+p);
  const b=mem[p],k=2*q+b,a=cold.table[k];used[k]=1;mem[p]=a%2;p+=a&2?1:-1;q=a>>>2;
 }
 const expected=cold.expected;if(mem[p-2]||mem[p-1]||expected.some((bit,i)=>mem[p+i]!==bit)||mem.subarray(p+expected.length).some(b=>b))
   throw Error('cold boundary is not the precise legacy frame: '+[q,p-bias,n,cold.width]);
 return {steps:n,head:p-bias,onesLeft:mem.subarray(0,p-2).reduce((a,b)=>a+b,0),used};
}
export {denseLoader,replay};
