import {makeRomProgram} from './frozen/stored.mjs';

function bytecode(spec,m,codeOptions={}) {
 const tokens=codeOptions.flat?(t=>t.slice()):makeRomProgram(spec).tokens, records=[];
 let variables=0;
 for(const r of spec.rules){
  const f=[r.head,...r.premises].map(s=>tokens(s)),names=[...new Set(f.flat().filter(x=>typeof x==='string'))];
  variables=Math.max(variables,names.length);
  const render=t=>t.length>=codeOptions.rawMinimum&&t.every(x=>typeof x==='number')?['@'+t.join('')]:[...t].reverse().map(a=>typeof a==='number'?String(a):'C'+(codeOptions.pooled?names.length-1-names.indexOf(a):names.indexOf(a)));
  records.push([...names.map((x,i)=>codeOptions.pooled?'P':'P'+i),...render(f[0]),'Q',...f.slice(1).reverse().flatMap(t=>[...render(t),'G']),'E']);
 }
 for(const word of (codeOptions.dictionary??[])){
  if(!/^[01]{2,}$/.test(word))throw Error('bad phrase');
  for(let j=0;j<records.length;j++){const f=records[j],out=[];
   for(let q=0;q<f.length;){let match=q+word.length<=f.length;
    for(let i=0;match&&i<word.length;i++)if(f[q+i]!==word[i])match=false;
    if(match){out.push(word);q+=word.length;}else out.push(f[q++]);}records[j]=out;}
 }
 const expanded=records.map(a=>a.flatMap(x=>x.startsWith('@')?[...x.slice(1)].reverse():/^[01]{2,}$/.test(x)?[...x]:[x]));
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
 const counts=new Map();for(const r of records)for(const x of r){const sym=x.startsWith('@')?'T':x;counts.set(sym,(counts.get(sym)||0)+1);}
 const nodes=[...counts].map(([sym,n])=>({sym,n,key:sym}));
 while(nodes.length>1){
  nodes.sort((a,b)=>a.n-b.n||a.key.localeCompare(b.key));
  const a=nodes.shift(),b=nodes.shift();nodes.push({kids:[a,b],n:a.n+b.n,key:'('+a.key+b.key+')'});
 }
 const codes=new Map();
 function assign(node,p){if(node.sym!==undefined)codes.set(node.sym,p);else node.kids.forEach((k,i)=>assign(k,p+i));}
 assign(nodes[0],'');
 const coded=records.map(r=>r.map(x=>x.startsWith('@')?codes.get('T')+x.slice(1):codes.get(x)).join(''));
 // Decode via the serialized bits and fixed prefix table, independently
 // of the replacement order. Compare every primitive opcode sequence.
 for(let i=0;i<coded.length;i++){let nd=nodes[0];const found=[];
  for(let p=0;p<coded[i].length;){nd=nd.kids[+coded[i][p++]];if(nd.sym!==undefined){
    if(nd.sym==='T'){let need=1;const field=[];while(need){if(p>=coded[i].length)throw Error('unterminated raw tree');
      const bit=coded[i][p++];field.push(bit);need+=bit==='1'?1:-1;}found.push(...field.reverse());}
    else if(/^[01]+$/.test(nd.sym))found.push(...nd.sym);else found.push(nd.sym);nd=nodes[0];}}
  if(nd!==nodes[0]||found.join('|')!==expanded[i].join('|'))throw Error('rule-image roundtrip');}
 return {tokens,records:coded,variables,tree:nodes[0],codes:Object.fromEntries(codes),expanded};
}
function build(spec,m,opts={}) {
 const {tokens,records,variables,tree,codes}=bytecode(spec,m,opts);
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
  if(sym==='T')return treeReader(cursor,[temp],move(temp,expected,run));
  if(sym==='E')return dispatch;if(sym==='Q')return compare;if(sym==='G')return addGoal;
  if(sym[0]==='C'){
   const j=Number(sym.slice(1));if(!opts.pooled)return copy(first+j,expected,run);
   let dest=poolCopy;for(let i=0;i<j;i++)dest=push(depth,0,dest);return dest;
  }
  if(sym[0]==='P')return opts.pooled?poolParse:parse(first+Number(sym.slice(1)),run);
  let out=run;for(const b of [...sym].reverse())out=push(expected,+b,out);return out;
 }
 function trie(node,f){if(node.sym!==undefined)return f(node.sym);return pop(cursor,reject,trie(node.kids[0],f),trie(node.kids[1],f));}
 bind(run,trie(tree,action));bind(skip,trie(tree,v=>v==='E'?select:v==='T'?treeReader(cursor,[],skip):skip));
 bind(select,pop(input,reject,opts.pooled?clear(first,run):run,skip));
 const next=clear(cursor,copy(rom,cursor,select));bind(dispatch,pop(goal,'HALT',push(goal,0,next),push(goal,1,next)));
 let start=dispatch;for(const b of tokens(spec.goal))start=push(goal,b,start);bind(setup,copy(C,input,start));
 const carry=label(),restore=move(temp,C,setup);bind(carry,pop(C,push(C,0,restore),push(C,1,restore),push(temp,0,carry)));
 let reset=carry;for(let i=1;i<stacks;i++)if(i!==rom)reset=clear(i,reset);bind(reject,reset);
 function resolve(v){while(typeof v==='string'&&v!=='HALT')v=alias.get(v);return v;}
 const program=rows.map(r=>r[0]==='push'?[...r.slice(0,3),resolve(r[3])]:[...r.slice(0,2),...r.slice(2).map(resolve)]);
 const romBits=records.join('').split('').map(Number),initial=[];
 for(let i=0;i<stacks;i++){initial.push(1);if(i===rom)for(const b of romBits)initial.push(2+b);}initial.push(1);
 return {program,stacks,start:resolve(setup),setup:resolve(setup),dispatch:resolve(dispatch),reject:resolve(reject),
   romBits,records,initial,image:romBits,imageStack:rom,rom,cursor,run:resolve(run),codes,tokens};
}
export {build,bytecode};
