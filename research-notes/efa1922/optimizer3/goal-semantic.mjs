import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build} from './goal-bytecode.mjs';
import {runFixture} from '../efa1988-20261127/backend/check-core.mjs';
const dir=new URL('.',import.meta.url),rd=n=>readFileSync(new URL(n,dir));
const spec=JSON.parse(rd('../efa1988-20261127/source/spec.json')),vm=build(spec,6,{pooled:true,unary:true,keepPool:true,deferCursor:true,goalRecord:true});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const tree=(n,seed)=>n===0?[0]:[1,...tree(seed%2?0:n-1,seed+1),...tree(seed%2?n-1:0,seed+2)];
function simulate(start,stacks,end,limit=4000000){
 let q=start,n=0;
 while(q!==end&&q!==vm.reject&&q!=='HALT'){
  if(++n>limit)throw Error('finite fixture exceeded explicit fuel');
  const [op,s,a,b,c]=vm.program[q];
  if(op==='push'){stacks[s].push(a);q=b}else{const x=stacks[s].pop();q=x===undefined?a:x===0?b:c}
 }
 return {q,n,stacks:stacks.map(s=>s.reverse())};
}
function single(goal,input,oldPool=[]){
 const st=Array.from({length:vm.stacks},()=>[]);
 st[7]=vm.romBits.slice().reverse();st[1]=input.slice().reverse();st[2]=goal.slice().reverse();st[8]=oldPool.slice().reverse();
 const [op,s,a,b,c]=vm.program[vm.dispatch];
 if(op!=='pop')throw Error('dispatch expected pop');
 const x=st[s].pop();const first=x===undefined?a:x===0?b:c;
 return simulate(first,st,vm.dispatch);
}
const pairs=Object.entries(vm.codes);
for(const [a,ca]of pairs)for(const [b,cb]of pairs)if(a!==b&&cb.startsWith(ca))throw Error('nonprefix code');
const report={records:0,primitiveOperations:0,recordCases:0,rejections:0,poolCases:0,parseCases:0,maxRecordInstructions:0,fixtures:[]};
const parseCode=bits=>{
 let at=0,out=[];
 while(at<bits.length){const match=pairs.filter(([,c])=>bits.startsWith(c,at));if(match.length!==1)throw Error('bad code');
  const [op,c]=match[0];at+=c.length;
  if(op==='C'){let d=0;while(bits[at]==='0'){at++;d++;}if(bits[at++]!=='1')throw Error('truncated unary distance');out.push('C'+d);}
  else if(/^[01]+$/.test(op))out.push(...op);else out.push(op)}
 return out;
};
if(!same(parseCode(vm.bootstrap),spec.goal.slice().reverse().map(String).concat(["G","E"])))throw Error("wrong bootstrap record");
report.bootstrapBits=vm.bootstrap.length;
for(let i=0;i<spec.rules.length;i++){
 const r=spec.rules[i],parts=[r.head,...r.premises],names=[...new Set(parts.flat().filter(x=>typeof x==='string'))];
 const emit=p=>p.slice().reverse().map(x=>typeof x==='number'?String(x):'C'+(names.length-1-names.indexOf(x)));
 const expected=[...names.map(()=>'P'),...emit(r.head),'Q',...r.premises.slice().reverse().flatMap(p=>[...emit(p),'G']),'E'];
 const decoded=parseCode(vm.records[i]);if(!same(expected,decoded))throw Error('wrong clause image '+i);
 report.records++;report.primitiveOperations+=decoded.length;
 for(let trial=0;trial<6;trial++){
  const fields=names.map((_,j)=>tree((trial+3*j)%16,(trial+5*j)%13));
  const inst=p=>p.flatMap(x=>typeof x==='number'?[x]:fields[names.indexOf(x)]);
  const head=inst(r.head),suffix=[1,0,0],tail=[1,0,1],selector=[...Array(i).fill(1),0];
  const input=[...selector,...fields.flat(),...tail],oldPool=[1,1,0],res=single([...head,...suffix],input,oldPool);
  if(res.q!==vm.dispatch||!same(res.stacks[2],[...r.premises.flatMap(inst),...suffix])||
   !same(res.stacks[1],tail)||!same(res.stacks[7],vm.romBits)||
   !same(res.stacks[8],[...fields.slice().reverse().flat(),...oldPool])||
   [0,3,4,5,9,10].some(j=>res.stacks[j].length))throw Error('record postcondition '+i+'/'+trial);
  report.recordCases++;report.maxRecordInstructions=Math.max(report.maxRecordInstructions,res.n);
  const bad=head.slice();bad[0]^=1;
  if(single([...bad,...suffix],input).q!==vm.reject)throw Error('bad head accepted');report.rejections++;
  if(single([...head,...suffix],[...selector,...fields.flat()].slice(0,-1)).q!==vm.reject)throw Error('short field accepted');report.rejections++;
 }
}
// Test the exact splice entry separately with arbitrary old expected words,
// every valid distance, and fields whose boundaries differ in shape and length.
for(let k=1;k<=5;k++)for(let d=0;d<k;d++)for(let trial=0;trial<12;trial++){
 const fields=Array.from({length:k},(_,j)=>tree((trial+2*j)%21,trial+7*j));
 const pool=fields.flat(),suffix=[1,0,1,1,0,0,1],input=[0,1,0],counter=[1,1,0];
 const st=Array.from({length:vm.stacks},()=>[]);
 st[0]=counter.slice().reverse();st[1]=input.slice().reverse();st[3]=suffix.slice().reverse();
 st[7]=vm.romBits.slice().reverse();st[8]=pool.slice().reverse();st[10]=Array(d).fill(0);
 const res=simulate(vm.poolCopy,st,vm.run);
 if(res.q!==vm.run||!same(res.stacks[8],pool)||!same(res.stacks[3],[...fields[d],...suffix])||
  !same(res.stacks[0],counter)||!same(res.stacks[1],input)||!same(res.stacks[7],vm.romBits)||
  [4,5,9,10].some(j=>res.stacks[j].length))throw Error('pool restoration '+k+'/'+d+'/'+trial);
 report.poolCases++;
}
for(let trial=0;trial<24;trial++){
 const field=tree(trial,trial+1),pool=tree(trial%5,trial+4),tail=[1,1,0,1];
 const st=Array.from({length:vm.stacks},()=>[]);st[1]=[...field,...tail].reverse();st[8]=pool.slice().reverse();
 const res=simulate(vm.poolParse,st,vm.run);
 if(res.q!==vm.run||!same(res.stacks[8],[...field,...pool])||!same(res.stacks[1],tail)||
  [4,5,9,10].some(j=>res.stacks[j].length))throw Error('parse preservation');
 report.parseCases++;
}
for(const f of JSON.parse(rd('../efa1988-20261127/source/fixtures.json'))){
 const [ok,steps]=runFixture(vm,f.goal,f.script,100000000);
 if(!ok||runFixture(vm,spec.goal,f.script,100000000)[0]||runFixture(vm,f.goal,f.script.slice(0,-1),100000000)[0])throw Error('ordinary EFA fixture '+f.name);
 report.fixtures.push({name:f.name,nodes:f.nodes,bits:f.script.length,steps,wrongGoalRejected:true,truncationRejected:true});
}
const toy={rules:[{name:'toy',head:[0],premises:[]}],goal:[0]},toyvm=build(toy,6,{pooled:true,unary:true,keepPool:true,deferCursor:true,goalRecord:true});
if(!runFixture(toyvm,[0],[0],100000)[0])throw Error('empty-parameter clause failed');
report.emptyParameterClause=true;

// Rejection retains only old cursor among the otherwise reset work words.
// Before the next selector the dispatch routine must erase it and copy ROM.
function advance(start,st,finish){
 let q=start,n=0;
 while(q!==finish){
  if(++n>1000000||q==='HALT')throw Error('reset continuation limit');
  const [op,k,a,b,c]=vm.program[q];
  if(op==='push'){st[k].push(a);q=b}else{const x=st[k].pop();q=x===undefined?a:x===0?b:c;}
 }
 return {q,n,st};
}
report.resetContinuationCases=0;
for(let t=0;t<30;t++){
 const word=Array.from({length:t%13},(_,i)=>(i+t)%3?1:0),next=word.slice();
 let at=0;while(at<next.length&&next[at]===1){next[at]=0;at++}
 if(at===next.length)next.push(0);else next[at]=1;
 const oldCursor=Array.from({length:23+t},(_,i)=>(i+t)%2);
 const st=Array.from({length:vm.stacks},(_,j)=>Array.from({length:3+j+t%4},(_,i)=>(i+j)%2));
 st[0]=word.slice().reverse();st[6]=oldCursor.slice().reverse();st[7]=vm.romBits.slice().reverse();
 advance(vm.reject,st,vm.setup);
 if(!same(st[0].slice().reverse(),next)||!same(st[6].slice().reverse(),oldCursor)||
  !same(st[7].slice().reverse(),vm.romBits)||
  [1,2,3,4,5,8,9,10].some(k=>st[k].length))throw Error('reset invariant');
 advance(vm.setup,st,vm.dispatch);advance(vm.dispatch,st,vm.select);
 if(!same(st[0].slice().reverse(),next)||!same(st[1].slice().reverse(),next)||
  !same(st[2].slice().reverse(),spec.goal)||!same(st[6].slice().reverse(),vm.romBits.slice(vm.bootstrap.length))||
  !same(st[7].slice().reverse(),vm.romBits)||[3,4,5,8,9,10].some(k=>st[k].length))throw Error('deferred cursor invariant');
 report.resetContinuationCases++;
}

report.bootstrapCases=0;
for(let t=0;t<20;t++){
 const st=Array.from({length:vm.stacks},()=>[]);
 const input=Array.from({length:t+3},(_,i)=>(i+t)%2),counter=input.slice().reverse(),pool=[1,1,0];
 st[0]=counter.slice().reverse();st[1]=input.slice().reverse();st[8]=pool.slice().reverse();
 st[7]=vm.romBits.slice().reverse();st[6]=vm.romBits.slice().reverse();
 advance(vm.run,st,vm.dispatch);
 if(!same(st[0].slice().reverse(),counter)||!same(st[1].slice().reverse(),input)||
    !same(st[8].slice().reverse(),pool)||!same(st[2].slice().reverse(),spec.goal)||
    !same(st[6].slice().reverse(),vm.romBits.slice(vm.bootstrap.length))||
    [3,4,5,9,10].some(k=>st[k].length))throw Error('bootstrap disturbed data');
 advance(vm.dispatch,st,vm.select);
 if(!same(st[0].slice().reverse(),counter)||!same(st[1].slice().reverse(),input)||
    !same(st[8].slice().reverse(),pool)||!same(st[2].slice().reverse(),spec.goal)||
    !same(st[6].slice().reverse(),vm.romBits.slice(vm.bootstrap.length))||
    [3,4,5,9,10].some(k=>st[k].length))throw Error('bootstrap skip disturbed data');
 report.bootstrapCases++;
}
report.codes=vm.codes;
report.pins=Object.fromEntries(['goal-bytecode.mjs','../efa1988-20261127/source/spec.json','../efa1988-20261127/source/fixtures.json'].map(n=>[n,createHash('sha256').update(rd(n)).digest('hex')]));
writeFileSync(new URL('goal-semantic-receipt.json',dir),JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify(report));
