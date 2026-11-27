import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {makeRomProgram,reorder,frequencyOrder} from '../z-champion-20261127/stored.mjs';
import {headerMachine} from '../z-champion-20261127/research/header.mjs';
import {cover} from '../z-champion-20261127/research/partial.mjs';
const source=JSON.parse(readFileSync(new URL('../z-champion-20261127/rules.json',import.meta.url)));
const v=makeRomProgram(source),vm=reorder(v,frequencyOrder(v)),b=headerMachine(vm,'group','decode');
const ref=Buffer.from(cover(vm,b,14).mask),other=readFileSync(new URL('independent-mask.bin',import.meta.url));
if(ref.length!==other.length)throw Error('unequal mask lengths');
const differences=[];
for(let i=0;i<ref.length;i++)if(ref[i]!==other[i])differences.push(i);
if(differences.length)throw Error('conflicting row IDs '+differences.join(','));
const result={rowPositions:ref.length,covered:ref.reduce((s,b)=>s+b,0),differences:0,maskSHA256:createHash('sha256').update(ref).digest('hex')};
console.log(JSON.stringify(result));writeFileSync(new URL('comparison.json',import.meta.url),JSON.stringify(result,null,2)+'\n');

