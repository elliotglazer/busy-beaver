import {writeFileSync,readFileSync} from 'node:fs';
import {zRules} from './frozen/rules.mjs';
import {semanticFixtures,runFixture} from './frozen/verify.mjs';
import {reorder,frequencyOrder} from './frozen/stored.mjs';
import {headerMachine} from './frozen/research/header.mjs';
import {cover,foldPartial} from './frozen/research/partial.mjs';
import {build} from './codec.mjs';
const dir=new URL('.',import.meta.url),spec=zRules(),ref=build(spec,0,{pooled:true,dictionary:['00101']});
const shapes={Z:'0',S:'10a',F:'0',I:'101ab',A:'1101001ab',M:'11001ab',E:'1110001ab',
 Th:'1100a',W:'110100a',N:'10a',D:'1110001ab',NF:'110101001ab',VS:'111001001a1b1cd',Sub:'110110001a1b1cd'};
function flatten(t,out=[]){
 if(typeof t==='string'){out.push(t);return out;}
 for(const x of shapes[t[0]]){if(x==='1'||x==='0')out.push(+x);else flatten(t[1+'abcd'.indexOf(x)],out);}
 return out;
}
function single(goal,input){
 const stacks=Array.from({length:ref.stacks},()=>[]);
 stacks[7]=[...ref.romBits].reverse();stacks[1]=[...input].reverse();stacks[2]=[...goal].reverse();
 let q=ref.dispatch,n=0;
 do{
  if(++n>2000000)throw Error('record bound');
  const [op,s,b,k,o]=ref.program[q],a=stacks[s];
  if(op==='push'){a.push(b);q=k;}else {const f=a.pop();q=f===undefined?b:f===0?k:o;}
 }while(q!==ref.dispatch&&q!==ref.reject&&q!=='HALT');
 return {q,n,stacks:stacks.map(a=>a.reverse())};
}
const eq=(a,b)=>a.join('')===b.join('');
const tree=(n,seed)=>n===0?[0]:[1,...tree(seed%2?0:n-1,seed+1),...tree(seed%2?n-1:0,seed+2)];
let cases=0,negatives=0,ops=0,max=0;
for(let i=0;i<spec.rules.length;i++){
 const rule=spec.rules[i],parts=[rule.head,...rule.premises].map(x=>flatten(x)),names=[...new Set(parts.flat().filter(x=>typeof x==='string'))];
 const codes=Object.entries(ref.codes).map(([op,s])=>[s,op]),bits=ref.records[i];let at=0;const opsRead=[];
 while(at<bits.length){const row=codes.find(([c])=>bits.startsWith(c,at));if(!row)throw Error('invalid prefix');
   at+=row[0].length;if(/^[01]+$/.test(row[1]))opsRead.push(...row[1]);else opsRead.push(row[1]);}
 const emit=p=>p.slice().reverse().map(x=>typeof x==='number'?String(x):'C'+(names.length-1-names.indexOf(x)));
 const expected=[...names.map(()=> 'P'),...emit(parts[0]),'Q',...parts.slice(1).reverse().flatMap(t=>[...emit(t),'G']),'E'];
 if(opsRead.join('|')!==expected.join('|'))throw Error('wrong primitive image '+i);ops+=opsRead.length;
 for(let j=0;j<6;j++){
   const trees=names.map((v,k)=>tree((j+2*k)%9,(j+5*k)%11));
   const substitute=p=>p.flatMap(x=>typeof x==='number'?[x]:trees[names.indexOf(x)]);
   const head=substitute(parts[0]),tail=[1,0,0],inputTail=[1,0,1],fields=trees.flat();
   const selector=[...Array(i).fill(1),0],input=[...selector,...fields,...inputTail];
   const r=single([...head,...tail],input);
   if(r.q!==ref.dispatch||!eq(r.stacks[2],[...parts.slice(1).flatMap(substitute),...tail])||
    !eq(r.stacks[1],inputTail)||!eq(r.stacks[7],ref.romBits)||
    !eq(r.stacks[8],trees.slice().reverse().flat())||
    [0,3,4,5,9,10].some(k=>r.stacks[k].length))throw Error('wrong recorded postcondition '+i+'/'+j);
   cases++;max=Math.max(max,r.n);
   const bad=head.slice();bad[0]^=1;
   if(single([...bad,...tail],input).q!==ref.reject)throw Error('accepted wrong head');negatives++;
   if(single([...head,...tail],[...selector,...fields].slice(0,-1)).q!==ref.reject)throw Error('accepted truncated field');negatives++;
 }
}
const fx=semanticFixtures(spec,ref);
for(const p of fx.positive){if(!runFixture(ref,p.head,p.bits)[0]||runFixture(ref,spec.goal,p.bits)[0]||
 runFixture(ref,p.head,p.bits.slice(0,-1))[0])throw Error('semantic fixture');}
const toySpec={rules:[{name:'fixture',head:['Th',['F']],premises:[]}],goal:['Th',['F']]},toy0=build(toySpec,0,{pooled:true,dictionary:['00101']}),
 toy=reorder(toy0,frequencyOrder(toy0)),bh=headerMachine(toy,'group','decode'),t=cover(toy,bh,4),mt=foldPartial(t.table,t.mask).table;
let q=0,p=0,steps=0;const cells=new Set();
while(q!==mt.length/2){if(++steps>500000)throw Error('toy failed');const a=mt[2*q+Number(cells.has(p))];
 if(a&1)cells.add(p);else cells.delete(p);p+=a&2?1:-1;q=a>>>2;}
const receipt={rules:spec.rules.length,distinctCodes:Object.keys(ref.codes).length,romBits:ref.romBits.length,ops,cases,negatives,maxRecordSteps:max,proofFixtures:fx.positive.length,toy:{states:mt.length/2,steps}};
writeFileSync(new URL('semantic-receipt.json',dir),JSON.stringify(receipt,null,2)+'\n');console.log(JSON.stringify(receipt));

