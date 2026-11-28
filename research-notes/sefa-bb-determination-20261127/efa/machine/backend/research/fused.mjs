import { binaryMachine, compress } from '../table.mjs';

function stackCore(stacks) {
  const desc=[],ids=new Map(),states=[];
  function id(kind,...args) {
    const key=[kind,...args].join(':');
    if(!ids.has(key)){ids.set(key,desc.length);desc.push([kind,...args]);}
    return ids.get(key);
  }
  const start=id('home','pop',0);
  for(const op of ['pop','push0','push1'])for(let s=0;s<stacks;s++)id('home',op,s);
  for(let q=0;q<desc.length;q++) {
    const [kind,v,k]=desc[q];
    function delta(s) {
      const same=(d,t)=>[s,d,t],left=r=>id('return',r);
      if(kind==='home')return same(1,s===1?id('seek',v,k):id('trap'));
      if(kind==='seek') {
        if(s===0)return same(1,id('trap'));
        if(k)return same(1,s===1?id('seek',v,k-1):q);
        if(v!=='pop')return [v==='push0'?2:3,1,id('carry',s)];
        return s===1?same(-1,left(0)):same(1,id('copy',s-1));
      }
      if(kind==='carry')return s===0?[v,-1,left(0)]:[v,1,id('carry',s)];
      if(kind==='copy')return s===0?same(-1,id('finish',v)):same(-1,id('put',s,v));
      if(kind==='put')return [v,1,id('skip',k)];
      if(kind==='skip')return same(1,id('copy',v));
      if(kind==='finish')return [0,-1,left(v)];
      if(kind==='return')return s===0?same(1,id('done',v)):same(-1,q);
      if(kind==='done'||kind==='trap')return same(1,q);
      throw Error('unknown wide phase '+kind);
    }
    states.push([0,1,2,3].map(delta));
  }
  return {start,states,ids,metadata:desc};
}

function headerMachine(vm,ordering='group',outbound='carry') {
  if(!Number.isInteger(vm.stacks)||vm.stacks<=0||vm.program.length===0||vm.program.length>2**25)
    throw Error('program outside the finite header checker bounds');
  const validTarget=q=>q==='HALT'||(Number.isInteger(q)&&q>=0&&q<vm.program.length);
  if(vm.start==='HALT'||!validTarget(vm.start)||vm.program.some(row=>
    !Number.isInteger(row[1])||row[1]<0||row[1]>=vm.stacks||
    !(row[0]==='push'?row.length===4&&(row[2]===0||row[2]===1)&&validTarget(row[3]):
      row[0]==='pop'&&row.length===5&&row.slice(2).every(validTarget))))
    throw Error('invalid bit-stack program');
  const addresses=vm.program.map((row,i)=>i);
  const group=i=>{const [op,s,b]=vm.program[i];return (op==='pop'?'pop':'push'+b)+':'+s};
  if(ordering==='group')addresses.sort((a,b)=>group(a).localeCompare(group(b))||a-b);
  else if(ordering==='result')addresses.sort((a,b)=>vm.program[a].slice(-2).join().localeCompare(vm.program[b].slice(-2).join())||a-b);
  const variant=Number(process.env.LAYOUT??125);
  if(variant>=200){const a=variant-200; [addresses[25],addresses[26]]=[addresses[26],addresses[25]]; [addresses[a],addresses[a+1]]=[addresses[a+1],addresses[a]];} else if(variant>=100){const a=variant-100; if(a+1>=addresses.length)throw Error("index"); [addresses[a],addresses[a+1]]=[addresses[a+1],addresses[a]];} else if(variant){
    const blocks=new Map();
    for(const q of addresses){const key=group(q);if(!blocks.has(key))blocks.set(key,[]);blocks.get(key).push(q);}
    let seed=variant;
    const rng=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};
    const shuffle=a=>{for(let j=a.length-1;j>0;j--){const k=rng()%(j+1);[a[k],a[j]]=[a[j],a[k]];}};
    const ordered=[...blocks.values()];
    if(variant%4===1)ordered.sort((a,b)=>b.length-a.length);
    if(variant%4===2)ordered.reverse();
    if(variant%4===3)shuffle(ordered);
    for(const a of ordered){
      const mode=Math.floor(variant/4)%4;
      if(mode===1)a.reverse();
      if(mode===2)a.sort((x,y)=>vm.program[x].slice(vm.program[x][0]==='pop'?2:3).join(':').localeCompare(vm.program[y].slice(vm.program[y][0]==='pop'?2:3).join(':'))||x-y);
      if(mode===3)shuffle(a);
    }
    addresses.splice(0,addresses.length,...ordered.flat());
  }
  const numbers=new Map(addresses.map((q,n)=>[q,n])), width=Math.max(1,Math.ceil(Math.log2(addresses.length)));
  const wide=stackCore(vm.stacks),binary=binaryMachine(wide,true),rows=[],handles=new Map();
  function alloc(){const q=rows.length;rows.push(null);return q}
  function named(name){if(!handles.has(name))handles.set(name,alloc());return handles.get(name)}
  function set(q,a,b=a){if(rows[q]!==null)throw Error('duplicate action');rows[q]=[a,b];}
  function same(q,d,t){set(q,[0,d,t],[1,d,t]);}
  const start=alloc(),boot=alloc(),entry=vm.program.map(alloc),trap=alloc();same(trap,1,trap);
  const go=new Map(),print=new Map(),read=new Map();
  const dense=wide.states.map(()=>alloc());
  const body=new Array(binary.table.length/2);
  for(let q=0;q<body.length;q++)body[q]=q%3===0&&q/3<dense.length?dense[q/3]:alloc();
  const site=(kind,...rest)=>dense[wide.ids.get([kind,...rest].join(':'))];
  const done=Array.from({length:3},(_,r)=>wide.ids.get('done:'+r));
  for(let q=0;q<body.length;q++){
    if(q%3===0&&done.includes(q/3))continue;
    const act=b=>{const a=binary.table[2*q+b];return [a%2,a&2?1:-1,body[a>>>2]];};
    set(body[q],act(0),act(1));
  }
  function walk(n,d,t){
    if(!n)return t;const key=[n,d,t].join(':');if(go.has(key))return go.get(key);
    const q=alloc();go.set(key,q);same(q,d,walk(n-1,d,t));return q;
  }
  function emit(bits,t){
    const key=bits.join('')+':'+t;if(print.has(key))return print.get(key);
    const q=alloc();print.set(key,q);
    set(q,[bits[0],bits.length===1?1:-1,bits.length===1?t:emit(bits.slice(1),t)]);
    return q;
  }
  function target(address,r) {
    if(address>=addresses.length)return trap;
    const row=vm.program[addresses[address]],t=row[0]==='push'?row[3]:row[2+r];
    return t==='HALT'?-1:entry[t];
  }
  const fused=new Map();
  function decoder(prefix,left,r){
    if(left===1){
      const actions=[0,1].map(b=>{const t=target(2*prefix+b,r);return fused.get(t)??[b,1,t];});
      const key='f:'+actions.flat().join(':');if(read.has(key))return read.get(key);
      const q=alloc();read.set(key,q);set(q,...actions);return q;
    }
    if(!left)return target(prefix,r);
    const z=decoder(2*prefix,left-1,r),o=decoder(2*prefix+1,left-1,r),key=z+':'+o;
    if(read.has(key))return read.get(key);
    const q=alloc();read.set(key,q);set(q,[0,1,z],[1,1,o]);return q;
  }
  same(start,-1,boot);set(boot,[0,-1,entry[vm.start]]);
  function groupDecoder(prefix,left){
    if(!left){
      if(prefix>=addresses.length)return trap;
      const i=addresses[prefix],row=vm.program[i],op=row[0]==='pop'?'pop':'push'+row[2];
      return walk(2,1,site('home',op,row[1]));
    }
    const z=groupDecoder(2*prefix,left-1),o=groupDecoder(2*prefix+1,left-1),key=z+':'+o;
    if(read.has(key))return read.get(key);
    const q=alloc();read.set(key,q);set(q,[0,1,z],[1,1,o]);return q;
  }
  const destinations=outbound==='decode'?[groupDecoder(0,width-1),groupDecoder(1,width-1)]:null;
  for(let i=0;i<vm.program.length;i++){
    const [op,s,b]=vm.program[i],g=op==='pop'?'pop':'push'+b;
    const bits=Array.from({length:width},(_,j)=>(numbers.get(i)>>j)&1);
    const after=destinations?destinations[bits[width-1]]:walk(width+1,1,site('home',g,s));
    set(entry[i],[0,-1,emit(bits,after)]);fused.set(entry[i],[bits[0],-1,emit(bits.slice(1),after)]);
  }
  for(let r=0;r<3;r++)same(site('done',r),-1,walk(width+1,-1,decoder(0,width,r)));
  const size=rows.length;
  if(4*size+3>0x7fffffff)throw Error('binary action exceeds signed Int32 range');
  const table=Int32Array.from(rows.flat().map(([b,d,t])=>4*(t<0?size:t)+(d===1?2:0)+b));
  return {table,entry,fused,addresses,width,start,wide,binary,quotient:compress(table),body,done,
    counts:{entry:entry.length,emitter:print.size,walk:go.size,decoder:read.size,wide:wide.states.length}};
}
export { stackCore, headerMachine };





