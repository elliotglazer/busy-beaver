from pathlib import Path
p=Path(__file__).parent;R=p.parent
s=(R/'efa1988-20261127/verify-semantics.mjs').read_text()
s=s.replace("'./bytecode.mjs'","'./goal-bytecode.mjs'").replace("'./backend/","'../efa1988-20261127/backend/").replace("'source/","'../efa1988-20261127/source/")
s=s.replace('build(spec,8,','build(spec,6,').replace('build(toy,8,','build(toy,6,').replace('deferCursor:true','deferCursor:true,goalRecord:true')
s=s.replace("['bytecode.mjs',","['goal-bytecode.mjs',")
s=s.replace('!same(st[6].slice().reverse(),vm.romBits)','!same(st[6].slice().reverse(),vm.romBits.slice(vm.bootstrap.length))')
a='for(let i=0;i<spec.rules.length;i++){' 
b='if(!same(parseCode(vm.bootstrap),spec.goal.slice().reverse().map(String).concat(["G","E"])))throw Error("wrong bootstrap record");\nreport.bootstrapBits=vm.bootstrap.length;\n'+a
assert a in s;s=s.replace(a,b,1)
s=s.replace("'semantic-receipt.json'","'goal-semantic-receipt.json'")
# An explicit bootstrap test executes the real dispatch body with arbitrary untouched data.
pos=s.index('report.codes=vm.codes;')
extra='''report.bootstrapCases=0;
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
'''
s=s[:pos]+extra+s[pos:]
(p/'goal-semantic.mjs').write_text(s,encoding='utf8',newline='\n')
(p/'goal-vm.mjs').write_text('''import {readFileSync} from 'node:fs';
import {build} from './goal-bytecode.mjs';
import {reorder,frequencyOrder} from '../efa1988-20261127/backend/stored.mjs';
export const spec=JSON.parse(readFileSync(new URL('../efa1988-20261127/source/spec.json',import.meta.url)));
export function makeVM(m=6,unary=true){const b=build(spec,m,{pooled:true,unary,keepPool:true,deferCursor:true,goalRecord:true});return reorder(b,frequencyOrder(b));}
''',encoding='utf8',newline='\n')
s=(R/'z-dense-loader-20261127/pool-independent.mjs').read_text()
s=s.replace('../z1739-v4-20261127/frozen/','../efa1988-20261127/backend/').replace('../efa1988-20261127/backend/rules.json','../efa1988-20261127/source/spec.json').replace('../efa-optimizer2-20261127/bytecode.mjs','goal-bytecode.mjs').replace("'./pool-experiment.mjs'","'./goal-vm.mjs'").replace("'pool-experiment.mjs'","'goal-vm.mjs'").replace("'./loader.mjs'","'../efa1988-20261127/loader.mjs'").replace("'loader.mjs'","'../efa1988-20261127/loader.mjs'")
s=s.replace('pool-prices.json','goal-prices.json').replace('pool-map.json','goal-map.json').replace('pool-mask.bin','goal-mask.bin').replace('pool-independent-mask.bin','goal-independent-mask.bin').replace('pool-physical-receipt.json','goal-physical-receipt.json').replace('target.steps','target.startup')
(p/'goal-independent.mjs').write_text(s,encoding='utf8',newline='\n')