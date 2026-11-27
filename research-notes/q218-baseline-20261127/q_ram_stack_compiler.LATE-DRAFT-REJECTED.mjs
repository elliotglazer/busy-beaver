// Fixed-width binary-register / array language to literal push/pop stacks.
// Every scalar has W bits, least significant bit first. Arrays append W-bit
// cells at the stack top; aget indexes chronologically from the bottom.
import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

export function compile(spec){
 const rows=[],aliases=new Map(), names=new Map();let serial=0;
 const stack=n=>{if(!names.has(n))names.set(n,names.size);return names.get(n)};
 const C=stack('$candidate'),W=stack('$width'),IN=stack('$input'),J=stack('$jump');
 const scratch=Array.from({length:14},(_,i)=>stack('$scratch'+i));
 const [T,A,B,R,K,IX,X,Y,Z,CT,WT,RT,U,V]=scratch;
 for(const r of spec.registers)stack(r);
 for(const a of spec.arrays)stack(a);
 for(const f of spec.functions)stack('$ret:'+f.name);
 const fresh=()=>'$L'+(++serial),bind=(l,q)=>{aliases.set(l,q);return l};
 const ins=r=>{const q=rows.length;rows.push(r);return q};
 const push=(s,b,k)=>ins(['push',s,b,k]);
 const pop=(s,e,z,o)=>ins(['pop',s,e,z,o]);
 const go=k=>pop(J,k,k,k);
 const reject='$reject',phase='$phase',accept='HALT';
 const clear=(s,k)=>{const l=fresh();return bind(l,pop(s,k,l,l))};
 const move=(s,t,k)=>{const l=fresh();return bind(l,pop(s,k,push(t,0,l),push(t,1,l)))};
 function copy(s,t,k,tmp=T){
  if(s===t||s===tmp||t===tmp)throw Error('copy alias');
  const l=fresh();bind(l,pop(tmp,k,push(s,0,push(t,0,l)),push(s,1,push(t,1,l))));
  return move(s,tmp,l);
 }
 const clone=(s,t,k,tmp=T)=>clear(t,copy(s,t,k,tmp));
 function set(s,value,k){
  const bits=BigInt(value).toString(2);let tail=k;
  for(let i=bits.length-1;i>=0;i--)tail=push(s,Number(bits[i]),tail);
  // Runtime executes the outer push first: high bits then low bits.
  const zeros=fresh();bind(zeros,pop(K,tail,push(s,0,zeros),reject));
  let consume=zeros;for(let i=0;i<bits.length;i++)consume=pop(K,reject,consume,reject);
  return clear(s,copy(W,K,consume));
 }
 function delta(s,up,k){
  const l=fresh(),restore=move(R,s,k);
  bind(l,pop(s,reject,up?push(s,1,restore):push(R,1,l),up?push(R,0,l):push(s,0,restore)));
  return l;
 }
 function cmp(a,b,lt,eq,gt){
  const states=[fresh(),fresh(),fresh()];
  const ends=[lt,eq,gt];
  for(let st=0;st<3;st++){
   const after0=pop(B,reject,states[st],states[0]);
   const after1=pop(B,reject,states[2],states[st]);
   bind(states[st],pop(A,pop(B,ends[st],reject,reject),after0,after1));
  }
  return copy(a,A,copy(b,B,states[1]));
 }
 function arith(a,b,out,sub,k){
  const states=[fresh(),fresh()];
  for(let carry=0;carry<2;carry++){
   const choice=av=>{
    const branch=bv=>{const x=sub?av-bv-carry:av+bv+carry;
     const bit=((x%2)+2)%2,next=sub?(x<0?1:0):(x>=2?1:0);
     return push(R,bit,states[next]);};
    return pop(B,reject,branch(0),branch(1));};
   const end=carry?reject:pop(B,move(R,out,k),reject,reject);
   bind(states[carry],pop(A,end,choice(0),choice(1)));
  }
  return copy(a,A,copy(b,B,clear(out,states[0])));
 }
 function shl(s,bit,k){return move(s,R,pop(R,reject,move(R,s,push(s,bit,k)),move(R,s,push(s,bit,k))))}
 function aget(arr,index,out,k){
  const loop=fresh(),skip=fresh(),take=fresh();
  bind(skip,pop(WT,delta(IX,false,loop),pop(A,reject,push(arr,0,skip),push(arr,1,skip)),reject));
  bind(take,pop(WT,move(A,arr,k),pop(A,reject,push(arr,0,push(out,0,take)),push(arr,1,push(out,1,take))),reject));
  // A holds the reverse whole array. Each oldest cell is MSB-first.
  bind(loop,cmp(IX,stack('$zero'),copy(W,WT,take),copy(W,WT,take),copy(W,WT,skip)));
  // cmp's scratch A conflicts with the reversed array: use U as that array.
  function rewriteArrayTemp(q,seen=new Set()){} // Kept out of the emitted graph.
  return {unimplemented:true};
 }
 // Array access uses a private reversed-array stack U; comparisons consume A/B.
 function get(arr,index,out,k){
  const loop=fresh(),skip=fresh(),take=fresh();
  bind(skip,pop(WT,delta(IX,false,loop),pop(U,reject,push(arr,0,skip),push(arr,1,skip)),reject));
  bind(take,pop(WT,move(U,arr,k),pop(U,reject,push(arr,0,push(out,0,take)),push(arr,1,push(out,1,take))),reject));
  const zero=stack('$zero');
  bind(loop,cmp(IX,zero,copy(W,WT,take),copy(W,WT,take),copy(W,WT,skip)));
  return clone(index,IX,clear(out,move(arr,U,loop)));
 }
 function apop(arr,out,k){
  const l=fresh();bind(l,pop(WT,move(R,out,k),pop(arr,reject,push(R,0,l),push(R,1,l)),reject));
  return clear(out,copy(W,WT,l));
 }
 const labels=new Map();for(const f of spec.functions)for(let i=0;i<f.code.length;i++)labels.set(f.name+':'+i,f.name+':'+i);
 const calls=new Map(spec.functions.map(f=>[f.name,[]]));
 for(const f of spec.functions)for(let i=0;i<f.code.length;i++){const r=f.code[i];if(r[0]==='call')calls.get(r[1]).push(f.name+':'+(i+1));}
 const retBits=new Map([...calls].map(([f,x])=>[f,Math.max(1,Math.ceil(Math.log2(Math.max(1,x.length))))]));
 const callAt=new Map();for(const [f,cs] of calls)cs.forEach((k,i)=>callAt.set(f+'@'+k,i));
 function returnTree(s,targets,width,prefix=0){
  if(!width)return targets[prefix]??reject;
  return pop(s,reject,returnTree(s,targets,width-1,2*prefix),returnTree(s,targets,width-1,2*prefix+1));
 }
 const returns=new Map([...calls].map(([f,cs])=>[f,returnTree(stack('$ret:'+f),cs,retBits.get(f))]));
 for(const f of spec.functions)for(let i=f.code.length-1;i>=0;i--){
  const r=f.code[i],op=r[0],next=f.name+':'+(i+1),target=x=>f.name+':'+x;let q;
  if(op==='set')q=set(stack(r[1]),r[2],next);
  else if(op==='mov')q=r[1]===r[2]?go(next):clone(stack(r[2]),stack(r[1]),next);
  else if(op==='inc'||op==='dec')q=delta(stack(r[1]),op==='inc',next);
  else if(op==='add'||op==='sub')q=arith(stack(r[2]),stack(r[3]),stack(r[1]),op==='sub',next);
  else if(op==='shl')q=shl(stack(r[1]),r[2],next);
  else if(op==='eq')q=cmp(stack(r[1]),stack(r[2]),target(r[4]),target(r[3]),target(r[4]));
  else if(op==='lt')q=cmp(stack(r[1]),stack(r[2]),target(r[3]),target(r[4]),target(r[4]));
  else if(op==='jmp')q=go(target(r[1]));
  else if(op==='get')q=get(stack(r[1]),stack(r[2]),stack(r[3]),next);
  else if(op==='push')q=copy(stack(r[2]),stack(r[1]),next);
  else if(op==='pop')q=apop(stack(r[1]),stack(r[2]),next);
  else if(op==='clear')q=clear(stack(r[1]),next);
  else if(op==='empty')q=pop(stack(r[1]),target(r[2]),push(stack(r[1]),0,target(r[3])),push(stack(r[1]),1,target(r[3])));
  else if(op==='bit')q=pop(IN,reject,target(r[1]),target(r[2]));
  else if(op==='input_empty')q=pop(IN,target(r[1]),push(IN,0,target(r[2])),push(IN,1,target(r[2])));
  else if(op==='call'){
   const ret=stack('$ret:'+r[1]),num=callAt.get(r[1]+'@'+next),width=retBits.get(r[1]);q=r[1]+':0';
   // Push low bits first so the return decoder reads most significant first.
   for(let j=width-1;j>=0;j--)q=push(ret,(num>>j)&1,q);
  }
  else if(op==='return')q=returns.get(f.name);
  else if(op==='reject')q=go(reject);
  else if(op==='accept')q=go(accept);
  else throw Error('unknown operation '+op);
  bind(f.name+':'+i,q);
 }
 // One fixed final predecessor makes header address bytes canonical at PHASE.
 const trampolinePop=pop(J,phase,phase,phase),trampoline=push(J,0,trampolinePop);
 const carry=fresh(),restore=move(R,C,trampoline);
 bind(carry,pop(C,push(C,1,restore),push(C,1,restore),push(R,0,carry)));
 let reset=carry;for(let s=names.size-1;s>=0;s--)if(s!==C)reset=clear(s,reset);bind(reject,reset);
 let init=spec.entry+':0';
 // Candidate input is MSB-first; C stays minimal binary LSB-first.
 init=copy(C,R,move(R,IN,init));
 const count=fresh();bind(count,pop(U,init,delta(stack('$n'),true,count),delta(stack('$n'),true,count)));
 init=copy(C,U,count);
 for(const r of [...spec.registers].reverse())init=set(stack(r),0,init);
 const grow=fresh();bind(grow,pop(U,init,push(W,0,grow),push(W,0,grow)));
 init=copy(C,U,grow);
 for(let j=0;j<spec.widthPadding;j++)init=push(W,0,init);
 bind(phase,init);
 const resolve=q=>{const seen=new Set();while(typeof q==='string'&&q!=='HALT'){
  if(seen.has(q)||!aliases.has(q))throw Error('unresolved/cyclic label '+q);seen.add(q);q=aliases.get(q);}return q;};
 const program=rows.map(r=>r[0]==='push'?[...r.slice(0,3),resolve(r[3])]:[...r.slice(0,2),...r.slice(2).map(resolve)]);
 const named=Object.fromEntries([...names]);
 return {program,stacks:names.size,start:trampoline,initial:Array(names.size+1).fill(1),
  phase:resolve(phase),reject:resolve(reject),trampoline,trampolinePop,candidate:C,width:W,input:IN,
  names:named,registers:spec.registers,arrays:spec.arrays,widthPadding:spec.widthPadding,
  sourceInstructions:spec.functions.reduce((n,f)=>n+f.code.length,0),
  sourceLabels:Object.fromEntries([...aliases].filter(([k])=>!k.startsWith('$')).map(([k])=>[k,resolve(k)]))};
}

export function runVm(vm,candidate,{limit=100000000,stopAtReject=true}={}){
 const stacks=Array.from({length:vm.stacks},()=>[]);
 const bits=BigInt(candidate).toString(2);if(BigInt(candidate)>0)stacks[vm.candidate]=[...bits].map(Number);
 let q=vm.start,steps=0,maxBits=stacks[vm.candidate].length;const counts=new Map();
 while(q!=='HALT'){
  if(stopAtReject&&q===vm.reject)return {accepted:false,steps,stacks,q,maxBits};
  if(++steps>limit)throw Error('VM fuel exhausted at '+q);
  const [op,s,a,b,c]=vm.program[q];
  if(op==='push'){stacks[s].push(a);q=b;}else{const x=stacks[s].pop();q=x===undefined?a:x===0?b:c;}
  if((steps&1023)===0)maxBits=Math.max(maxBits,stacks.reduce((n,s)=>n+s.length,0));
 }
 return {accepted:true,steps,stacks,q,maxBits};
}
