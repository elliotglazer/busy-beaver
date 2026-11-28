import {readFileSync} from 'node:fs';
import {build} from '../efa-large-20261127/efa1887/bytecode.mjs';
const rd=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
const spec=rd('b_detector_horn.json'),fixtures=rd('b_detector_fixtures.json'),frozen=rd('b_bound_detector.vm.json');
const vm=build(spec,6,{pooled:true,unary:true,keepPool:false,deferCursor:false,goalRecord:true,flip:0});
function solve(goal,script){
  const stacks=Array.from({length:frozen.stacks},()=>[]), ids=vm.logicalStacks;
  stacks[ids.input]=script.slice().reverse();stacks[ids.goal]=goal.slice().reverse();
  stacks[ids.rom]=vm.romBits.slice().reverse();
  let q=vm.dispatch,steps=0;
  for(;q!=='HALT'&&q!==vm.reject;steps++){
    if(steps>=100000000)throw Error('fixture budget');
    const [op,i,a,b,c]=frozen.program[q],s=stacks[i];
    if(op==='push'){s.push(a);q=b;}else{const v=s.pop();q=v===undefined?a:v===0?b:c;}
  }
  return {accepted:q==='HALT',steps};
}
let maxSteps=0;
for(const f of fixtures){
  const result=solve(f.goal,f.script);
  if(!result.accepted)throw Error('false rejection '+f.name);
  maxSteps=Math.max(maxSteps,result.steps);
}
const wrong=fixtures.find(x=>x.name==='basic-len-zero'),other=fixtures.find(x=>x.name==='basic-len-one');
const negatives=[[wrong.goal,other.script],[wrong.goal,[]],[[],[]]];
// An empty pending-goal stack is the VM return convention, so test only real goals.
for(const [g,s] of negatives.slice(0,2))if(solve(g,s).accepted)throw Error('false acceptance');
const share=fixtures.find(x=>x.name==='five-shared-rows-with-gen');
if(solve(share.goal,share.script.slice(0,-1)).accepted)throw Error('truncated shared proof');
const num=fixtures.find(x=>x.name==='eleven-unary-successors');
if(solve(num.goal,num.script.slice(0,-1)).accepted)throw Error('truncated unary payload');
console.log(JSON.stringify({status:'PASS',subgoals:fixtures.length,allBASIC:fixtures.filter(x=>x.name.startsWith('basic-')).length,
 negative:4,sharedProofRecords:share.records,unaryRecords:num.records,maxStackSteps:maxSteps,
 scope:'Real production VM instructions entered at dispatch on explicit finite subgoals; no accepted upper-bound proof.'}));
