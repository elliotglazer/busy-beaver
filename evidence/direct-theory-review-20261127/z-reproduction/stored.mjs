import { makeProgram } from './program.mjs';
function compactTokens(spec) {
  const nil=null, pair=(l,r)=>[l,r];
  const allTrees=[[nil]];
  for(let n=1;n<=5;n++){
    const level=[];
    for(let l=0;l<n;l++)for(const x of allTrees[l])for(const y of allTrees[n-1-l])level.push(pair(x,y));
    allTrees.push(level);
  }
  const frequency=new Map();
  function count(t){if(typeof t==='string')return;frequency.set(t[0],(frequency.get(t[0])||0)+1);for(const x of t.slice(1))count(x)}
  for(const r of spec.rules)for(const t of [r.head,...r.premises])count(t);
  const codebook=new Map();for(const group of [['S'],['I','A','M','E'],['Th','N','W','D','NF','VS','Sub']]){
    group.sort((a,b)=>(frequency.get(b)||0)-(frequency.get(a)||0));group.forEach((s,i)=>codebook.set(s,allTrees.flat()[i]))
  }
  function tokens(term,out=[]){
    if(typeof term==='string'){out.push(term);return out}
    if(term[0]==='Z'||term[0]==='F'){out.push(0);return out}
    const raw=t=>{if(t===null){out.push(0);return}out.push(1);raw(t[0]);raw(t[1])};
    out.push(1);raw(codebook.get(term[0]));const args=term.slice(1);
    for(let i=0;i<args.length;i++){if(i+1<args.length)out.push(1);tokens(args[i],out)}return out;
  }
  return tokens;
}
function packBits(bits) {
  const s=[...bits].reverse(), n=s.length, costs=new Float64Array(n+1), choice=Array(n);
  const lcp=new Int32Array(n+1);
  const gamma=n=>{const b=n.toString(2);return '0'.repeat(b.length-1)+b};
  const width=n=>2*Math.floor(Math.log2(n))+1;
  for(let i=n-1;i>=0;i--){
    let best=2+costs[i+1], candidate=[0,s[i]], longest=0;
    const byLength=[];
    for(let d=1;d<=i;d++){
      const len=lcp[d]=s[i]===s[i-d]?1+lcp[d]:0;
      if(len<3)continue;longest=Math.max(longest,len);
      if(!byLength[len]||d<byLength[len])byLength[len]=d;
    }
    let nearest=Infinity;
    for(let len=longest;len>=3;len--){
      if(byLength[len])nearest=Math.min(nearest,byLength[len]);
      const cost=1+width(nearest)+width(len-2)+costs[i+len];
      if(cost<best){best=cost;candidate=[1,nearest,len]}
    }
    costs[i]=best;choice[i]=candidate;
  }
  const encoded=[],decoded=[];
  for(let i=0;i<n;){
    const [isRef,value,len]=choice[i];
    if(!isRef){encoded.push(0,value);decoded.push(value);i++;continue}
    encoded.push(...('1'+gamma(value)+gamma(len-2)).split('').map(Number));
    for(let j=0;j<len;j++)decoded.push(decoded[decoded.length-value]);i+=len;
  }
  if(decoded.join('')!==s.join(''))throw Error('lossy ROM pack');
  return encoded;
}
function makeRomProgram(spec, compact=true, packed=false) {
  const C=0, input=1, goal=2, expected=3, temp=4, todo=5, cursor=6, rom=7, firstVariable=8;
  const tokens=compact?compactTokens(spec):makeProgram(spec).tokens;
  const records=[];let variables=0;
  function numberBits(n,width){return n.toString(2).padStart(width,'0')}
  for(const rule of spec.rules){
    const head=tokens(rule.head), body=rule.premises.map(p=>tokens(p));
    const vars=[...new Set([head,...body].flat().filter(t=>typeof t==='string'))];
    variables=Math.max(variables,vars.length);
    function render(seq){return [...seq].reverse().map(k=>typeof k==='number'?'0'+k:
      '100'+numberBits(vars.indexOf(k),3)).join('')}
    records.push(vars.map((_,i)=>'101'+numberBits(i,3)).join('')+render(head)+'110'+
      [...body].reverse().map(t=>render(t)+'1110').join('')+'1111');
  }
  if(variables>8)throw Error('three-bit variable index exhausted');
  const stacks=firstVariable+variables, romBits=records.join('').split('').map(Number);
  const rows=[], named=new Map(), aliases=new Map();let serial=0;
  const label=()=> '#'+(++serial), bind=(k,v)=>{aliases.set(k,v);return k};
  function ins(r){const key=JSON.stringify(r);if(named.has(key))return named.get(key);
    const q=rows.length;rows.push(r);named.set(key,q);return q}
  const push=(s,b,k)=>ins(['push',s,b,k]),pop=(s,e,z,o)=>ins(['pop',s,e,z,o]);
  const reject=label(), dispatch=label(), setup=label(), select=label(), run=label(), skip=label();
  function clear(s,k){const a=label();return bind(a,pop(s,k,a,a))}
  function move(s,t,k){const a=label();return bind(a,pop(s,k,push(t,0,a),push(t,1,a)))}
  function copy(s,t,k){const a=label();bind(a,pop(temp,k,push(s,0,push(t,0,a)),push(s,1,push(t,1,a))));return move(s,temp,a)}
  function parse(s,k){const a=label(),rd=pop(input,reject,push(temp,0,a),push(temp,1,push(todo,0,push(todo,0,a))));
    bind(a,pop(todo,move(temp,s,k),rd,rd));return clear(s,push(todo,0,a))}
  const compare=label();
  bind(compare,pop(expected,run,pop(goal,reject,compare,reject),pop(goal,reject,reject,compare)));
  const putGoal=move(expected,temp,move(temp,goal,run));
  const get=(a,b)=>pop(cursor,reject,a,b);
  function field(list,at=0,p=0){if(at===3)return list[p]??reject;
    return get(field(list,at+1,2*p),field(list,at+1,2*p+1))}
  const load=Array.from({length:variables},(_,i)=>copy(firstVariable+i,expected,run));
  const parsers=Array.from({length:variables},(_,i)=>parse(firstVariable+i,run));
  const literal=get(push(expected,0,run),push(expected,1,run));
  bind(run,get(literal,get(get(field(load),field(parsers)),get(compare,get(putGoal,dispatch)))));
  let skip3=skip;for(let j=0;j<3;j++)skip3=get(skip3,skip3);
  bind(skip,get(get(skip,skip),get(get(skip3,skip3),get(skip,get(skip,select)))));
  bind(select,pop(input,reject,run,skip));
  const next=clear(cursor,copy(rom,cursor,select));
  bind(dispatch,pop(goal,'HALT',push(goal,0,next),push(goal,1,next)));
  let startGoal=dispatch;for(const b of tokens(spec.goal))startGoal=push(goal,b,startGoal);
  bind(setup,copy(C,input,startGoal));
  const carry=label(), restore=move(temp,C,setup);
  bind(carry,pop(C,push(C,0,restore),push(C,1,restore),push(temp,0,carry)));
  let reset=carry;for(let j=1;j<stacks;j++)if(j!==rom)reset=clear(j,reset);bind(reject,reset);
  let entry=setup, image=romBits, imageStack=rom;
  if(packed){
    image=packBits(romBits);imageStack=input;
    const depth=todo, dist=goal, remaining=expected, stash=temp;
    function gamma(t,end){
      const prefix=label(), loop=label(), twice=label();
      const nextBit=pop(input,reject,loop,push(t,0,loop));
      bind(twice,pop(t,move(cursor,t,nextBit),push(cursor,0,push(cursor,0,twice)),reject));
      bind(loop,pop(depth,end,twice,reject));
      bind(prefix,pop(input,reject,push(depth,0,prefix),push(t,0,loop)));
      return prefix;
    }
    const token=label(), repeat=label(), seek=label();
    const restore=[0,1].map(b=>{
      const a=label();
      return bind(a,pop(stash,push(rom,b,repeat),
        push(rom,0,push(dist,0,a)),push(rom,1,push(dist,0,a))));
    });
    bind(seek,pop(dist,pop(rom,reject,push(rom,0,restore[0]),push(rom,1,restore[1])),
      pop(rom,reject,push(stash,0,seek),push(stash,1,seek)),reject));
    bind(repeat,pop(remaining,clear(dist,token),seek,reject));
    const count=gamma(remaining,push(remaining,0,push(remaining,0,repeat)));
    const offset=gamma(dist,pop(dist,reject,count,reject));
    bind(token,pop(input,setup,pop(input,reject,push(rom,0,token),push(rom,1,token)),offset));
    entry=token;
  }
  const resolve=q=>{while(typeof q==='string'&&q!=='HALT'){if(!aliases.has(q))throw Error('unbound '+q);q=aliases.get(q)}return q};
  const program=rows.map(r=>r[0]==='push'?[...r.slice(0,3),resolve(r[3])]:[...r.slice(0,2),...r.slice(2).map(resolve)]);
  const initial=[];for(let j=0;j<stacks;j++){initial.push(1);if(j===imageStack)for(const b of image)initial.push(2+b)}initial.push(1);
  return {program,stacks,start:resolve(entry),setup:resolve(setup),dispatch:resolve(dispatch),reject:resolve(reject),
    initial,image,imageStack,romBits,records,rom,cursor,run:resolve(run),tokens};
}
function prefixLoader(body,symbols) {
  const bits=symbols.flatMap(s=>[s>>1,s%2]).reverse();
  const n=bits.length+1,m=body.length/2, table=new Int32Array(2*(n+m));
  for(let i=0;i<bits.length;i++){
    const action=4*(i+1)+bits[i];table[2*i]=table[2*i+1]=action;
  }
  table[2*(n-1)]=4*n+2;table[2*(n-1)+1]=4*n+3;
  for(let i=0;i<body.length;i++)table[2*n+i]=body[i]+4*n;
  return table;
}
function blockLoader(body, symbols, width) {
  const bits=symbols.flatMap(s=>[s>>1,s%2]).reverse();
  const pad=(width-bits.length%width)%width;
  const data=[...Array(pad).fill(0),...bits], blocks=[];
  for(let i=0;i<data.length;i+=width)blocks.push(data.slice(i,i+width));
  const rows=[], label=()=>{let q=rows.length;rows.push(null);return q};
  const set=(q,a,b=a)=>{if(rows[q]!==null)throw Error('duplicate loader row');rows[q]=[a,b]};
  const start=label(), grow=Array.from({length:width+1},label),turn=label(),
    skip=Array.from({length:width+1},label),index=Array.from({length:blocks.length+1},label),
    gate=label(),scan=label(),finish=label(),home=label();
  set(start,[0,-1,grow[0]]);
  for(let i=0;i<grow.length;i++)set(grow[i],[1,-1,grow[i+1]??turn]);
  set(turn,[0,1,skip[0]]);
  for(let i=0;i<skip.length;i++)set(skip[i],[1,1,skip[i+1]??index[0]]);
  set(gate,[0,-1,scan]);
  set(scan,[1,-1,grow[1]],[1,-1,scan]);
  const suffix=new Map([['',gate]]);
  function printer(word){const key=word.join('');if(suffix.has(key))return suffix.get(key);
    const next=printer(word.slice(1)), q=label();suffix.set(key,q);set(q,[word[0],-1,next]);return q;}
  for(let i=0;i<blocks.length;i++)set(index[i],[blocks[i][0],-1,printer(blocks[i].slice(1))],[1,1,index[i+1]]);
  set(index[blocks.length],[0,-1,finish],[1,1,index[blocks.length]]);
  set(finish,[0,1,home]);set(home,[0,1,'BODY']);
  const offset=rows.length,m=body.length/2,out=new Int32Array(2*(offset+m));
  for(let q=0;q<offset;q++)for(let b=0;b<2;b++){
    const [w,d,v]=rows[q][b];out[2*q+b]=4*(v==='BODY'?offset:v)+(d===1?2:0)+w;
  }
  for(let i=0;i<body.length;i++)out[2*offset+i]=body[i]+4*offset;
  return {table:out, offset, blocks:blocks.length, width, pad, suffixes:suffix.size-1,
    steps:blocks.length**2+blocks.length*(3*width+5)+2*width+7};
}
function reorder(vm, order) {
  const to=new Map(order.map((old,i)=>[old,i])), blocks=Array.from({length:vm.stacks},()=>[]);let s=-1;
  for(const symbol of vm.initial){if(symbol===1)s++;else blocks[s].push(symbol)}
  const initial=[];for(const i of order)initial.push(1,...blocks[i]);initial.push(1);
  const program=vm.program.map(r=>[r[0],to.get(r[1]),...r.slice(2)]);
  return {...vm,program,initial,order};
}
function frequencyOrder(vm) {
  const counts=Array(vm.stacks).fill(0);
  for(const r of vm.program)counts[r[1]]++;
  return counts.map((n,i)=>[n,i]).sort((a,b)=>b[0]-a[0]||a[1]-b[1]).map(v=>v[1]);
}
export { makeRomProgram, prefixLoader, blockLoader, reorder, frequencyOrder, packBits };
