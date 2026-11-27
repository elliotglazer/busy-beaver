function makeProgram(spec) {
  const C=0, input=1, goal=2, expected=3, temp=4, todo=5, firstVariable=6;
  const nil=null, pair=(l,r)=>[l,r];
  const allTrees=[[nil]];
  for(let n=1;n<=5;n++){
    const level=[];
    for(let l=0;l<n;l++)for(const x of allTrees[l])for(const y of allTrees[n-1-l])level.push(pair(x,y));
    allTrees.push(level);
  }
  const tags=new Map(['I','A','M','Z','S','F','E','Th','W','N','D','NF','Sub','VS']
    .map((tag,i)=>[tag,allTrees.flat()[i]]));
  function tokens(term,out=[]) {
    if(typeof term==='string'){out.push(term);return out}
    const raw=(t)=>{if(t===null){out.push(0);return}out.push(1);raw(t[0]);raw(t[1])};
    if(!tags.has(term[0]))throw Error('unknown '+term[0]);
    out.push(1);raw(tags.get(term[0]));
    for(const child of term.slice(1)){out.push(1);tokens(child,out)}
    out.push(0);return out;
  }
  const rows=[], alias=new Map(), names=new Map();let serial=0;
  const label=()=> '#'+(++serial), bind=(s,t)=>{if(alias.has(s))throw Error('duplicate label');alias.set(s,t);return s};
  function ins(row){const key=JSON.stringify(row);if(names.has(key))return names.get(key);
    const pc=rows.length;rows.push(row);names.set(key,pc);return pc}
  const push=(s,b,k)=>ins(['push',s,b,k]), pop=(s,e,z,o)=>ins(['pop',s,e,z,o]);
  function clear(s,end){const a=label();return bind(a,pop(s,end,a,a))}
  function move(s,t,end){const a=label();return bind(a,pop(s,end,push(t,0,a),push(t,1,a)))}
  function copy(s,t,end){const a=label();bind(a,pop(temp,end,push(s,0,push(t,0,a)),push(s,1,push(t,1,a))));return move(s,temp,a)}
  const reject=label(), dispatch=label(), setup=label();
  function parse(s,end){
    const loop=label(), read=pop(input,reject,push(temp,0,loop),push(temp,1,push(todo,0,push(todo,0,loop))));
    bind(loop,pop(todo,move(temp,s,end),read,read));return clear(s,push(todo,0,loop));
  }
  function emit(seq,env,dest,end){let pc=end;for(const token of seq)
    pc=typeof token==='number'?push(dest,token,pc):copy(env.get(token),dest,pc);
    return pc}
  function compare(end){const a=label();return bind(a,pop(expected,end,
    pop(goal,reject,a,reject),pop(goal,reject,reject,a)))}
  const entries=[];let variables=0;
  for(const rule of spec.rules){
    const head=tokens(rule.head),body=rule.premises.map(p=>tokens(p));
    const vars=[...new Set([head,...body].flat().filter(t=>typeof t==='string'))];
    variables=Math.max(variables,vars.length);
    const env=new Map(vars.map((v,i)=>[v,firstVariable+i]));
    let pc=dispatch;
    for(const term of body) pc=emit(term,env,goal,pc);
    pc=emit(head,env,expected,compare(pc));
    for(const v of [...vars].reverse())pc=parse(env.get(v),pc);
    entries.push(pc);
  }
  const width=Math.ceil(Math.log2(entries.length)), stacks=firstVariable+variables;
  function select(depth,id){if(depth===width)return entries[id]??reject;
    return pop(input,reject,select(depth+1,id),select(depth+1,id+2**depth))}
  const decode=select(0,0);
  bind(dispatch,pop(goal,'HALT',push(goal,0,decode),push(goal,1,decode)));
  bind(setup,copy(C,input,emit(tokens(spec.goal),new Map(),goal,dispatch)));
  const carry=label(),restore=move(temp,C,setup);
  bind(carry,pop(C,push(C,0,restore),push(C,1,restore),push(temp,0,carry)));
  let reset=carry;for(let r=1;r<stacks;r++)reset=clear(r,reset);bind(reject,reset);
  const target=q=>{while(typeof q==='string'&&q!=='HALT'){if(!alias.has(q))throw Error('unbound label '+q);q=alias.get(q)}return q};
  const program=rows.map(r=>r[0]==='push'?[r[0],r[1],r[2],target(r[3])]:[r[0],r[1],...r.slice(2).map(target)]);
  return {program, stacks, start:target(setup), dispatch:target(dispatch), reject:target(reject),
    ruleStart:entries.map(target), width, tokens};
}
export { makeProgram };
