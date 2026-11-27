import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {makeRomProgram,reorder,frequencyOrder,blockLoader} from './stored.mjs';
import {wideMachine,binaryMachine,compress} from './table.mjs';
import {checkBinary,checkLoader,checkQuotient} from './check-core.mjs';
const dest=n=>fileURLToPath(new URL(n,import.meta.url));
const original=makeRomProgram(JSON.parse(readFileSync(dest('spec.json'))));
const vm=reorder(original,frequencyOrder(original)), wide=wideMachine(vm);
const binary=binaryMachine(wide,true), body=compress(binary.table), loader=blockLoader(body.table,vm.initial,14);
const outcomes=[];
function mustReject(label,f){
 try{f()}catch(e){outcomes.push([label,e.message]);return}
 throw Error('unexpected acceptance '+label);
}
const old=binary.table[0];binary.table[0]^=1;
mustReject('flipped macro output bit',()=>checkBinary(wide,binary));binary.table[0]=old;
binary.table[0]=4*(binary.table.length/2)+(old%4);
mustReject('premature halt target',()=>checkBinary(wide,binary));binary.table[0]=old;
const before=body.table[0];body.table[0]^=2;
mustReject('reversed quotient movement',()=>checkQuotient(binary.table,body));body.table[0]=before;
const first=loader.table[0];loader.table[0]=4*loader.offset;
mustReject('premature body entry',()=>checkLoader(loader,vm));loader.table[0]=first;
let changed=[...vm.initial],i=changed.findIndex(x=>x>=2);changed[i]=5-changed[i];
mustReject('one changed initialized ROM bit',()=>checkLoader(loader,{...vm,initial:changed}));
writeFileSync(dest('mutations.json'),JSON.stringify(outcomes,null,2)+'\n');
console.log(JSON.stringify(outcomes));
