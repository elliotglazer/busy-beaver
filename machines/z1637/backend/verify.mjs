function semanticFixtures(spec, vm) {
  const ruleByName=new Map(spec.rules.map((r,i)=>[r.name,[r,i]]));
  const F=['F'], Z=['Z'], S=x=>['S',x], I=(a,b)=>['I',a,b], A=(x,a)=>['A',x,a], M=(x,y)=>['M',x,y];
  function instantiate(t,e){if(typeof t==='string'){if(!(t in e))throw Error('missing '+t);return e[t]}
    return [t[0],...t.slice(1).map(v=>instantiate(v,e))]}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function step(name,env,children=[]){
    const [rule,id]=ruleByName.get(name),head=instantiate(rule.head,env);
    const premises=rule.premises.map(t=>instantiate(t,env));
    if(!same(premises,children.map(c=>c.head)))throw Error('bad independent fixture '+name);
    const variables=[...new Set([rule.head,...rule.premises].flat(Infinity).filter(x=>typeof x==='string'&&/^[a-z]$/.test(x)))];
    const bits=[...Array(id).fill(1),0,...variables.flatMap(v=>vm.tokens(env[v])),...children.flatMap(c=>c.bits)];
    return {head,bits};
  }
  const f=step('false-formula',{}),n0=step('zero-name',{}),n1=step('next-name',{x:Z},[n0]);
  const k=step('K',{a:F,b:F},[f,f]);
  const gen=step('generalization',{x:S(Z),a:k.head[1]},[n1,k]);
  const empty=step('empty-set',{}),regularity=step('foundation',{}),power=step('power-set',{});
  const n2=step('next-name',{x:S(Z)},[n1]);
  const d01=step('zero-positive',{x:Z},[n0]),d02=step('zero-positive',{x:S(Z)},[n1]);
  const d12=step('unequal-successors',{x:Z,y:S(Z)},[d01]);
  const no=step('absent-false',{x:S(Z)});
  const sep=step('separation',{x:Z,y:S(Z),z:S(S(Z)),a:F},[n0,n1,n2,f,d01,d02,d12,no]);
  const v0=step('reflexivity',{x:Z},[n0]);
  return {positive:[k,gen,empty,regularity,power,sep,v0],falseGoal:spec.goal};
}

function runFixture(vm,goal,inputBits,limit=3000000) {
  const stacks=Array.from({length:vm.stacks},()=>[]);
  stacks[vm.rom]=[...vm.romBits].reverse();stacks[1]=[...inputBits].reverse();stacks[2]=vm.tokens(goal).reverse();
  let q=vm.dispatch;
  for(let n=0;n<limit;n++){
    if(q==='HALT')return [true,n];
    if(q===vm.reject)return [false,n];
    const [op,s,a,b,c]=vm.program[q];
    if(op==='push'){stacks[s].push(a);q=b}
    else {const v=stacks[s].pop();q=v===undefined?a:v===0?b:c}
  }
  throw Error('fixture exceeded finite bound');
}

function checkLogical(vm,wide) {
  let checks=0;
  const encode=st=>{const t=[];for(const block of st){t.push(1);for(const b of block)t.push(2+b)}t.push(1);return t};
  for(let i=0;i<vm.program.length;i++){
    if(!wide.ids.has('vm:'+i))continue;
    for(const local of [[],[0],[1],[0,1,1],[1,0,1]]){
      const [op,s,a,b,c]=vm.program[i];
      const st=Array.from({length:vm.stacks},(_,j)=>j%3===0?[0,1]:j%3===1?[]:[1]);st[s]=local.slice();
      const tape=encode(st);let want;
      if(op==='push'){st[s].unshift(a);want=b}
      else {const z=st[s].shift();want=z===undefined?a:z===0?b:c}
      let p=0,q=wide.ids.get('vm:'+i),fuel=5000;
      const end=want==='HALT'?-1:wide.ids.get('vm:'+want);
      do {
        if(--fuel<0||q<0)throw Error('wide replay stopped early');
        const [w,d,v]=wide.states[q][tape[p]||0];tape[p]=w;p+=d;q=v;
      } while(q!==end||p!==0);
      const expected=encode(st),bound=Math.max(tape.length,expected.length);
      for(let k=-3;k<bound+3;k++)if((tape[k]||0)!==(expected[k]||0))throw Error('stack tape mismatch');
      checks++;
    }
  }
  return checks;
}

function checkBinary(wide,binary) {
  const table=binary.table, halt=table.length/2;let count=0;
  for(let q=0;q<wide.states.length;q++)for(let s=0;s<4;s++)for(let neighborhood=0;neighborhood<4;neighborhood++){
    const left=neighborhood&1,right=neighborhood>>1;
    const input=(left<<1)|((s>>1)<<2)|((s&1)<<3)|(right<<4);
    let tape=input,p=2,control=3*q;
    const [write,move,next]=wide.states[q][s],end=next<0?halt:3*next;
    const expected=(input&~12)|((write>>1)<<2)|((write&1)<<3);
    let n=0;
    do {
      if(++n>4||control===halt)throw Error('binary step has wrong endpoint');
      if(p<1||p>4)throw Error('binary step read outside its enumerated neighborhood');
      const action=table[2*control+((tape>>p)&1)];tape=(tape&~(1<<p))|((action&1)<<p);
      p+=action&2?1:-1;control=action>>>2;
    } while((p!==2+2*move||control!==end)&&n<4);
    if(p!==2+2*move||control!==end||tape!==expected)throw Error('binary macro mismatch at '+q);
    count++;
  }
  return count;
}

function checkQuotient(table, compressed) {
  const n=table.length/2,m=compressed.table.length/2;
  for(let q=0;q<n;q++){
    const v=compressed.renumber.get(compressed.representative[q]);if(v===undefined)continue;
    for(let b=0;b<2;b++){const a=table[2*q+b],t=a>>>2;
      const end=t===n?m:compressed.renumber.get(compressed.representative[t]);
      if(compressed.table[2*v+b]!==4*end+a%4)throw Error('quotient row mismatch');}
  }
  return m;
}
function checkLoader(machine,vm) {
  const cells=new Set();let q=0,p=0,n=0;
  for(;q!==machine.offset&&n<=machine.steps;n++){
    const a=machine.table[2*q+Number(cells.has(p))];if(a&1)cells.add(p);else cells.delete(p);
    p+=a&2?1:-1;q=a>>>2;
  }
  const bits=vm.initial.flatMap(s=>[s>>1,s&1]);
  if(q!==machine.offset||n!==machine.steps||cells.has(p-1)||cells.has(p-2)||
     !bits.every((b,i)=>Number(cells.has(p+i))===b)||[...cells].some(x=>x>=p+bits.length))throw Error('incorrect blank loader');
  return {steps:n,head:p,leftExteriorOnes:[...cells].filter(x=>x<p-2).length,
    initializedLogicalSymbols:vm.initial.length};
}
export { semanticFixtures, runFixture, checkLogical, checkBinary, checkQuotient, checkLoader };
