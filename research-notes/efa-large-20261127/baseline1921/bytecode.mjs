function bytecode(spec,m,codeOptions={}) {
 const tokens=t=>t.slice(), records=[];
 let variables=0;
 if(codeOptions.goalRecord)records.push([...tokens(spec.goal)].reverse().map(String).concat(["G","E"]));
 for(const r of spec.rules){
  const f=[r.head,...r.premises].map(s=>tokens(s)),names=[...new Set(f.flat().filter(x=>typeof x==='string'))];
  variables=Math.max(variables,names.length);
  const render=t=>[...t].reverse().map(a=>typeof a==='number'?String(a):'C'+(codeOptions.pooled?names.length-1-names.indexOf(a):names.indexOf(a)));
  records.push([...names.map((x,i)=>codeOptions.pooled?'P':'P'+i),...render(f[0]),'Q',...f.slice(1).reverse().flatMap(t=>[...render(t),'G']),'E']);
 }
 const expanded=records.map(a=>a.slice());
 // Every dictionary word denotes its entire literal-bit string.
 for(let it=0;it<m;it++){
  const freq=new Map();
  for(const record of records)for(let i=1;i<record.length;i++){const a=record[i-1],b=record[i];
   if(/^[01]+$/.test(a)&&/^[01]+$/.test(b)){const k=a+':'+b;freq.set(k,(freq.get(k)||0)+1);}}
  const cand=[...freq.entries()].filter(([k,n])=>n>=2&&k.length<=(codeOptions.limit??32)+1)
    .sort((a,b)=>b[1]-a[1]||a[0].length-b[0].length||a[0].localeCompare(b[0]))[0];
  if(!cand)break;
  const [a,b]=cand[0].split(':');
  for(let j=0;j<records.length;j++){const f=records[j],next=[];
   for(let i=0;i<f.length;i++){if(f[i]===a&&f[i+1]===b){next.push(a+b);i++;}else next.push(f[i]);}records[j]=next;}
 }
 const counts=new Map();for(const r of records)for(const x of r){
 const a=codeOptions.unary&&/^C\d+$/.test(x)?'C':x;counts.set(a,(counts.get(a)||0)+1);}
 const nodes=[...counts].map(([sym,n])=>({sym,n,key:sym}));
 while(nodes.length>1){
  nodes.sort((a,b)=>a.n-b.n||a.key.localeCompare(b.key));
  const a=nodes.shift(),b=nodes.shift();nodes.push({kids:[a,b],n:a.n+b.n,key:'('+a.key+b.key+')'});
 }
 // Number the original internal nodes before swapping any children.
 let internal=0;
 function orient(node){
  if(!node.kids)return;
  const j=internal++;
  for(const child of node.kids)orient(child);
  if((codeOptions.flip??0)&(2**j))node.kids.reverse();
 }
 orient(nodes[0]);
 const codes=new Map();
 function assign(node,p){if(node.sym!==undefined)codes.set(node.sym,p);else node.kids.forEach((k,i)=>assign(k,p+i));}
 assign(nodes[0],'');
 const coded=records.map(r=>r.map(x=>codeOptions.unary&&/^C\d+$/.test(x)?
 codes.get('C')+'0'.repeat(Number(x.slice(1)))+'1':codes.get(x)).join(''));
 // Decode via the serialized bits and fixed prefix table, independently
 // of the replacement order. Compare every primitive opcode sequence.
 for(let i=0;i<coded.length;i++){
  let at=0;const found=[];
  while(at<coded[i].length){
   let nd=nodes[0];while(nd.sym===undefined){if(at===coded[i].length)throw Error('short opcode');nd=nd.kids[+coded[i][at++]];}
   if(nd.sym==='C'){let distance=0;while(coded[i][at]==='0'){at++;distance++;}if(coded[i][at++]!=='1')throw Error('short distance');found.push('C'+distance);}
   else if(/^[01]+$/.test(nd.sym))found.push(...nd.sym);else found.push(nd.sym);
  }
  if(found.join('|')!==expanded[i].join('|'))throw Error('rule-image roundtrip');
 }
 return {tokens,records:codeOptions.goalRecord?coded.slice(1):coded,bootstrap:codeOptions.goalRecord?coded[0]:"",variables,tree:nodes[0],codes:Object.fromEntries(codes),expanded:codeOptions.goalRecord?expanded.slice(1):expanded};
}
function build(spec,m,opts={}) {
 const {tokens,records,bootstrap,variables,tree,codes}=bytecode(spec,m,opts);
 const C=0,input=1,goal=2,expected=3,temp=4,todo=5,cursor=6,rom=7,first=8,stash=9,depth=10;
 const stacks=opts.pooled?11:first+variables;
 const rows=[],memo=new Map(),alias=new Map();let serial=0;
 const label=()=>'#'+(++serial),bind=(l,r)=>{alias.set(l,r);return l;};
 function ins(r){const k=r.join('|');if(memo.has(k))return memo.get(k);const q=rows.length;rows.push(r);memo.set(k,q);return q;}
 const push=(s,b,t)=>ins(['push',s,b,t]),pop=(s,e,z,o)=>ins(['pop',s,e,z,o]);
 const reject=label(),dispatch=label(),setup=label(),select=label(),run=label(),skip=label();
 function clear(s,k){const l=label();return bind(l,pop(s,k,l,l));}
 function move(s,t,k){const l=label();return bind(l,pop(s,k,push(t,0,l),push(t,1,l)));}
 function copy(s,t,k){const l=label();bind(l,pop(temp,k,push(s,0,push(t,0,l)),push(s,1,push(t,1,l))));return move(s,temp,l);}
 function parse(s,k){const l=label(),rd=pop(input,reject,push(temp,0,l),push(temp,1,push(todo,0,push(todo,0,l))));
  bind(l,pop(todo,move(temp,s,k),rd,rd));return clear(s,push(todo,0,l));}
 const compare=label();bind(compare,pop(expected,run,pop(goal,reject,compare,reject),pop(goal,reject,reject,compare)));
 const addGoal=move(expected,temp,move(temp,goal,run));
 function treeReader(source,targets,end){
  const loop=label();
  function branch(bit){
   let dest=bit?push(todo,0,push(todo,0,loop)):loop;
   for(const i of targets)dest=push(i,bit,dest);
   return dest;
  }
  const rd=pop(source,reject,branch(0),branch(1));
  bind(loop,pop(todo,end,rd,rd));return push(todo,0,loop);
 }
 let poolCopy,poolParse;
 if(opts.pooled){
  poolParse=treeReader(input,[temp],move(temp,first,run));
  poolCopy=label();
  const chosen=treeReader(first,[stash,temp],move(temp,expected,move(stash,first,run)));
  const preceding=treeReader(first,[stash],poolCopy);
  bind(poolCopy,pop(depth,chosen,preceding,reject));
 }
 function action(sym){
  if(sym==='E')return dispatch;if(sym==='Q')return compare;if(sym==='G')return addGoal;
  if(sym==='C'){const l=label();return bind(l,pop(cursor,reject,push(depth,0,l),poolCopy));}
  if(sym[0]==='C'){
   const j=Number(sym.slice(1));if(!opts.pooled)return copy(first+j,expected,run);
   let dest=poolCopy;for(let i=0;i<j;i++)dest=push(depth,0,dest);return dest;
  }
  if(sym[0]==='P')return opts.pooled?poolParse:parse(first+Number(sym.slice(1)),run);
  let out=run;for(const b of [...sym].reverse())out=push(expected,+b,out);return out;
 }
 function trie(node,f){if(node.sym!==undefined)return f(node.sym);return pop(cursor,reject,trie(node.kids[0],f),trie(node.kids[1],f));}
 let skipDistance=skip;
 if(opts.unary){skipDistance=label();bind(skipDistance,pop(cursor,reject,skipDistance,skip));}
 bind(run,trie(tree,action));bind(skip,trie(tree,v=>v==='E'?select:v==='C'?skipDistance:skip));
 bind(select,pop(input,reject,opts.pooled&&!opts.keepPool?clear(first,run):run,skip));
 const next=clear(cursor,copy(rom,cursor,opts.goalRecord?skip:select));bind(dispatch,pop(goal,'HALT',push(goal,0,next),push(goal,1,next)));
 let start;
 if(opts.goalRecord)start=clear(cursor,copy(rom,cursor,run));
 else {start=dispatch;for(const b of tokens(spec.goal))start=push(goal,b,start);}
 bind(setup,copy(C,input,start));
 const carry=label(),restore=move(temp,C,setup);bind(carry,pop(C,push(C,0,restore),push(C,1,restore),push(temp,0,carry)));
 let reset=carry;for(let i=1;i<stacks;i++)if(i!==rom&&!(opts.deferCursor&&i===cursor))reset=clear(i,reset);bind(reject,reset);
 function resolve(v){while(typeof v==='string'&&v!=='HALT')v=alias.get(v);return v;}
 const program=rows.map(r=>r[0]==='push'?[...r.slice(0,3),resolve(r[3])]:[...r.slice(0,2),...r.slice(2).map(resolve)]);
 const romBits=(bootstrap+records.join('')).split('').map(Number),initial=[];
 for(let i=0;i<stacks;i++){initial.push(1);if(i===rom)for(const b of romBits)initial.push(2+b);}initial.push(1);
 return {program,stacks,start:resolve(setup),setup:resolve(setup),dispatch:resolve(dispatch),reject:resolve(reject),
   romBits,records,bootstrap,initial,image:romBits,imageStack:rom,rom,cursor,run:resolve(run),codes,tokens,
   poolParse:opts.pooled?resolve(poolParse):null,poolCopy:opts.pooled?resolve(poolCopy):null,
   variables,select:resolve(select),logicalStacks:{C,input,goal,expected,temp,todo,cursor,rom,first,stash,depth}};
}
export {build,bytecode};

