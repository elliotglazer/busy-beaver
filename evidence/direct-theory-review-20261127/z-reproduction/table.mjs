function wideMachine(vm) {
  const states=[], metadata=[], ids=new Map(), alphabet=[0,1,2,3], E=0, D=1;
  function state(tag, ...args) {
    if(tag==='vm' && args[0]==='HALT') return -1;
    const key=[tag,...args].join(':');
    if(ids.has(key))return ids.get(key);
    const id=metadata.length;metadata.push([tag,...args]);ids.set(key,id);return id;
  }
  const ret=k=>state('return',k);
  const start=vm.initial?state('vm',vm.start):state('boot',vm.stacks+1);
  for(let i=0;i<metadata.length;i++){
    const [tag,a,b]=metadata[i];
    states.push(alphabet.map(s=>{
      const step=(w,d,t)=>[w,d,t], unchanged=(d,t)=>step(s,d,t);
      if(tag==='boot')return a?step(D,1,state('boot',a-1)):unchanged(-1,ret(vm.start));
      if(tag==='return')return s===E?unchanged(1,state('vm',a)):unchanged(-1,i);
      if(tag==='vm')return s===D?unchanged(1,state('seek',a,vm.program[a][1])):unchanged(1,state('trap'));
      if(tag==='trap')return unchanged(1,i);
      if(tag==='seek'){
        if(s===E)return unchanged(1,state('trap'));
        if(b)return unchanged(1,s===D?state('seek',a,b-1):i);
        const r=vm.program[a];
        if(r[0]==='push')return step(2+r[2],1,state('carry',s,r[3]));
        if(s===D)return unchanged(-1,ret(r[2]));
        return unchanged(1,state('copyLeft',r[s+1]));
      }
      if(tag==='carry')return s===E?step(a,-1,ret(b)):step(a,1,state('carry',s,b));
      if(tag==='copyLeft')return s===E?unchanged(-1,state('finishLeft',a)):unchanged(-1,state('put',s,a));
      if(tag==='put')return step(a,1,state('skip',b));
      if(tag==='skip')return unchanged(1,state('copyLeft',a));
      if(tag==='finishLeft')return step(E,-1,ret(a));
      throw Error('bad state '+tag);
    }));
  }
  return {states, start, metadata, ids};
}

function binaryMachine(wide, fast) {
  const W=wide.states.length, rows=new Array(6*W), move=new Map(), write=new Map();
  const add=()=>{const q=rows.length/2;rows.push(0,0);return q};
  const pack=(w,d,q)=>q*4+(d===1?2:0)+w;
  const base=q=>q<0?-1:3*q;
  function align(d,q) {
    const key=2*(q+1)+(d===1?1:0);if(move.has(key))return move.get(key);
    const id=add();move.set(key,id);
    for(let b=0;b<2;b++)rows[2*id+b]=pack(b,d,base(q));
    return id;
  }
  function high(w,d,q) {
    const key=4*(q+1)+2*(d===1?1:0)+w;if(write.has(key))return write.get(key);
    const id=add();write.set(key,id);
    rows[2*id]=rows[2*id+1]=pack(w,d,align(d,q));return id;
  }
  for(let q=0;q<W;q++)for(let hi=0;hi<2;hi++){
    const read=3*q+1+hi;
    rows[6*q+hi]=pack(hi,1,read);
    for(let lo=0;lo<2;lo++){
      const [s,d,n]=wide.states[q][2*hi+lo],w=s>>1;
      rows[2*read+lo]=fast&&d===1&&w===hi?pack(s%2,1,base(n)):pack(s%2,-1,high(w,d,n));
    }
  }
  const size=rows.length/2, table=Int32Array.from(rows,a=>a<0?a+4*(size+1):a);
  return {table,start:3*wide.start};
}

function compress(table) {
  const n=table.length/2, stride=4*(n+1);
  if(stride*stride>=Number.MAX_SAFE_INTEGER)throw Error('transition key exceeds integer precision');
  let eq=Int32Array.from({length:n+1},(_,i)=>i), rounds=0;
  for(;;){
    const keys=new Map(),next=new Int32Array(n+1);next[n]=n;let changed=0;
    for(let q=0;q<n;q++){
      const a=table[2*q],b=table[2*q+1];
      const l=4*eq[a>>>2]+a%4,r=4*eq[b>>>2]+b%4,k=l*stride+r;
      if(!keys.has(k))keys.set(k,q);
      next[q]=keys.get(k);if(next[q]!==eq[q])changed++;
    }
    eq=next;rounds++;if(!changed)break;
  }
  const map=new Map([[eq[0],0]]),queue=[eq[0]],out=[];
  for(let i=0;i<queue.length;i++)for(let b=0;b<2;b++){
    const a=table[2*queue[i]+b],q=eq[a>>>2];
    if(q===n){out.push(-(4-a%4));continue}
    if(!map.has(q)){map.set(q,queue.length);queue.push(q)}
    out.push(4*map.get(q)+a%4);
  }
  const m=queue.length;
  return {table:Int32Array.from(out,a=>a<0?a+4*(m+1):a),rounds,representative:eq,renumber:map};
}
export { wideMachine, binaryMachine, compress };
