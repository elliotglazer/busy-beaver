import {rules} from './schema.mjs';
import {zRules} from '../z1618-20261127/backend/rules.mjs';
import {writeFileSync} from 'node:fs';
const data=rules(),base=zRules(),ix=base.rules.findIndex(r=>r.name==='extensionality');
if(JSON.stringify(data.rules.slice(0,ix))!==JSON.stringify(base.rules.slice(0,ix))||JSON.stringify(data.goal)!==JSON.stringify(base.goal))throw Error('generic calculus changed');
if(data.rules.length!==ix+2)throw Error('extra rules');
writeFileSync(new URL('rules.json',import.meta.url),JSON.stringify({genericRules:ix,...data},null,2));
import {makeVM} from './schema.mjs';
import {createHash} from 'node:crypto';
const vm=makeVM(), bitText=vm.romBits.join('');
writeFileSync(new URL('vm-image.json',import.meta.url),JSON.stringify({
 instructions:vm.program.length,registerStacks:vm.stacks,initialCells:vm.initial.length,
 romBits:bitText.length,asciiBitSHA256:createHash('sha256').update(bitText).digest('hex'),
 ruleRecords:vm.records.length,recordLengths:vm.records.map(r=>r.length),codes:vm.codes
},null,2));
