import {solve} from './fuseq.mjs';
import {vm,startup,emits,returns,core} from './fusecal.mjs';
import {writeFileSync,readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const q=solve('raw',32),sha256=createHash('sha256').update(readFileSync('efa1734.tm')).digest('hex');
writeFileSync('fusedcandidate.json',JSON.stringify({...q.stats,layout:125,rom:vm.romBits.length,emits,returns,core,startup:startup.steps,sha256})+'\n');
