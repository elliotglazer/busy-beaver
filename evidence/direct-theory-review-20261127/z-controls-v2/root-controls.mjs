import {zRules} from './rules.mjs';
import {makeRomProgram,reorder,frequencyOrder} from './stored.mjs';
import {wideMachine,binaryMachine,compress} from './table.mjs';
import {checkBinary,checkQuotient} from './verify.mjs';
import {writeFileSync} from 'node:fs';
const raw=makeRomProgram(zRules()),vm=reorder(raw,frequencyOrder(raw)),wide=wideMachine(vm),bin=binaryMachine(wide,true),body=compress(bin.table);
const good=checkBinary(wide,bin);
checkQuotient(bin.table,body);
const invalid={...bin,table:bin.table.slice()};invalid.table[0]^=1;
let negative=0;
try {checkBinary(wide,invalid);} catch(e) {if(!e.message.includes("binary macro mismatch"))throw e;negative++;}
const bad={...body,table:body.table.slice()};bad.table[0]^=1;
try {checkQuotient(bin.table,bad);} catch(e) {if(!e.message.includes("quotient row mismatch"))throw e;negative++;}
if(negative!==2)throw Error("A mutation was accepted");
const report={binary_cases:good,negative_cases:negative,read_window:"all pre-step heads explicitly checked in 1..4",scope:"finite macro and quotient controls"};
writeFileSync('root-controls.json',JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify(report));
