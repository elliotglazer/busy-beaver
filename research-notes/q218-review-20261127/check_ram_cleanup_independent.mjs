// Independent cleanup and nested return probes for the current finite compiler.
import {compile,runVm} from '../q218-baseline-20261127/q_ram_stack_compiler.mjs';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const expect=(x,m)=>{if(!x)throw Error(m)};
const value=s=>s.reduce((a,b)=>2n*a+BigInt(b),0n);
const regs=['$zero','$n','a','b','c','i'];
function spec(code,extra=[]){return {registers:regs,arrays:['heap'],entry:'main',widthPadding:8,functions:[{name:'main',code},...extra]}}
let checked=0;
// Three return addresses require a real two-bit dispatch, unlike two-call tests.
{
 const vm=compile(spec([['call','f'],['call','f'],['call','f'],['accept']],
  [{name:'f',code:[['inc','a'],['return']]}]));
 const r=runVm(vm,7n);expect(r.accepted,'three calls rejected');
 expect(value(r.stacks[vm.names.a])===3n,'two-bit return dispatch');
 expect(r.stacks[vm.names['$ret:f']].length===0,'return stack not empty');checked++;
}
// Recursive return frames use one per-function stack; registers are deliberately global.
{
 const vm=compile(spec([['set','a',5],['call','f'],['accept']],
  [{name:'f',code:[['eq','a','$zero',5,1],['dec','a'],['call','f'],['inc','b'],['return'],['return']]}]));
 const r=runVm(vm,7n);expect(r.accepted,'recursive return rejected');
 expect(value(r.stacks[vm.names.a])===0n&&value(r.stacks[vm.names.b])===5n,'recursive frame order');
 expect(r.stacks[vm.names['$ret:f']].length===0,'recursive return residue');checked++;
}
// Rejection inside two calls deliberately leaves both return frames and heap garbage.
// The complete reset must erase all of it before the one fixed trampoline returns.
const vm=compile(spec([
 ['set','a',85],['push','heap','a'],['set','b',170],['push','heap','b'],['call','f'],['accept']
],[
 {name:'f',code:[['push','heap','a'],['call','g'],['return']]},
 {name:'g',code:[['push','heap','b'],['reject']]}
]));
const stacks=Array.from({length:vm.stacks},()=>[]);
let q=vm.start,steps=0,phaseHits=0,dirtyResetControlVisits=0;
while(phaseHits<65){
 if(q===vm.phase){
  expect(value(stacks[vm.candidate])===BigInt(phaseHits),'candidate not incremented');
  expect(stacks[vm.candidate].join('')===(phaseHits?phaseHits.toString(2):''),'noncanonical candidate bits');
  for(let s=0;s<stacks.length;s++)if(s!==vm.candidate)expect(stacks[s].length===0,'phase residue at stack '+s);
  phaseHits++;
 }
 if(q===vm.reject){
  expect(stacks[vm.names['$ret:f']].length>0&&stacks[vm.names['$ret:g']].length>0,'test lost dirty return frames');
  expect(stacks[vm.names.heap].length>0,'test lost heap garbage');dirtyResetControlVisits++;
 }
 const [op,s,a,b,c]=vm.program[q];
 if(op==='push'){stacks[s].push(a);q=b;}
 else{const v=stacks[s].pop();q=v===undefined?a:v===0?b:c;}
 expect(q!=='HALT','rejecting fixture halted');
 expect(++steps<2000000,'test clock exhausted');
}
checked+=phaseHits;
const source=new URL('../q218-baseline-20261127/q_ram_stack_compiler.mjs',import.meta.url);
console.log(JSON.stringify({status:'PASS',checks:checked,canonicalPhaseHits:phaseHits,dirtyResetControlVisits,vmSteps:steps,
 sourceSha256:createHash('sha256').update(readFileSync(source)).digest('hex'),
 scope:'VM macro returns and complete reset; not ordinary Ref semantics or binary-table lowering'}));
