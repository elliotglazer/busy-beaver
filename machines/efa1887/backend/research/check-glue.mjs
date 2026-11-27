// Exhaustive control glue around a generic delimiter-file stack core.
function checkGraft(compiled) {
  const { table, body, binary, done, wide }=compiled;let rows=0;
  for(let q=0;q<binary.table.length/2;q++){
    if(q%3===0&&done.includes(q/3))continue;
    for(let b=0;b<2;b++) {
      const action=binary.table[2*q+b],target=body[action>>>2];
      if(table[2*body[q]+b]!==4*target+(action%4))throw Error('wrong graft row');
      rows++;
    }
  }
  if(body.length!==new Set(body).size||wide.states.length*3>body.length)throw Error('noninjective graft');
  return rows;
}
function checkGlue(vm,compiled) {
  const {table,addresses,width,entry,wide,body}=compiled,n=vm.program.length;
  if(addresses.length!==n||[...addresses].sort((a,b)=>a-b).some((x,i)=>x!==i))
    throw Error('invalid opcode bijection');
  const scratch=2**width, halt=table.length/2, low=-width-2;
  // Cells low..0 fit in a bit mask. Position 0 is the high bit of D and
  // the two guard cells are known zero. A read beyond this interval is an error.
  if(width>25)throw Error('window exceeds mask precision');
  function run(q,p,data,steps) {
    for(let i=0;i<steps;i++){
      if(q===halt||p<low||p>0)throw Error('glue read outside enumerated window');
      const bit=1<<(p-low),action=table[2*q+Number(Boolean(data&bit))];
      data=(action&1)?(data|bit):(data&~bit);q=action>>>2;p+=action&2?1:-1;
    }
    return {q,p,data};
  }
  const boot=run(compiled.start,0,0,2);
  if(boot.q!==entry[vm.start]||boot.p!==-2||boot.data)throw Error('wrong boot entry');
  let emission=0,dispatch=0;
  for(let code=0;code<n;code++){
    const i=addresses[code],row=vm.program[i],op=row[0]==='push'?'push'+row[2]:'pop';
    const home=body[3*wide.ids.get('home:'+op+':'+row[1])];
    let written=0;for(let j=0;j<width;j++)written|=((code>>j)&1)<<(width-j-1);
    // One guard step, width writes, then width+1 preserving right moves.
    for(let original=0;original<scratch;original++){
      const z=run(entry[i],-2,original,2*width+2);
      if(z.q!==home||z.p!==0||z.data!==written)throw Error('wrong header emission');
      emission++;
    }
    for(let r=0;r<3;r++){
      const d=body[3*wide.ids.get('done:'+r)];
      const z=run(d,0,written,2*width+2);
      const t=row[0]==='push'?row[3]:row[2+r];
      if(z.q!==(t==='HALT'?halt:entry[t])||z.p!==-2||z.data!==written)
        throw Error('wrong header dispatch');
      dispatch++;
    }
  }
  return {emission,dispatch,graftRows:checkGraft(compiled),scratchBits:width};
}
function badGlue(vm,c) {
  const mutate=idx=>{const table=c.table.slice();table[idx]^=1;return {...c,table};};
  function bad(f,msg){try{f();}catch(e){if(e.message===msg)return;throw e;}throw Error('mutation passed');}
  const emit=(c.table[2*c.entry[0]]>>>2);bad(()=>checkGlue(vm,mutate(2*emit)),'wrong header emission');
  const done=c.body[3*c.wide.ids.get('done:0')];
  bad(()=>checkGlue(vm,mutate(2*done)),'wrong header dispatch');
  const home=c.body[3*c.wide.ids.get('home:pop:0')];
  bad(()=>checkGraft(mutate(2*home)),'wrong graft row');
  return 3;
}
export { checkGlue,badGlue };

