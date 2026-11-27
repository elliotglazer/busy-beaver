import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {source,makeVM} from './search.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {cover,foldPartial} from './backend/research/partial.mjs';
import {denseLoader,replay} from './loader.mjs';
import {checkGlue,badGlue} from './backend/research/check-glue.mjs';
import {checkBinary} from './backend/check-core.mjs';
const dir=new URL('.',import.meta.url),rd=n=>readFileSync(new URL(n,dir)),report=JSON.parse(rd('receipt.json')),base=source(0),next=source(256);
for(const key of Object.keys(base.codes)){
 const expected=key==='E'?base.codes.Q:key==='Q'?base.codes.E:base.codes[key];
 if(next.codes[key]!==expected)throw Error('unexpected code change');
}
if(base.bootstrap.length!==next.bootstrap.length||base.records.some((r,i)=>r.length!==next.records[i].length))throw Error('record length changed');
const vm=makeVM(256),h=headerMachine(vm,'group','decode'),old=cover(vm,h,14),cold=denseLoader(h.table,vm.initial,8),sim=replay(cold),mask=sim.used;
mask.set(old.mask.subarray(old.loader.offset*2),cold.bodyOffset*2);
if(!Buffer.from(mask).equals(rd('mask.bin')))throw Error('mask differs');
const fold=foldPartial(cold.table,mask,true),literal=Array.from(fold.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
if(literal!==rd(report.filename).toString())throw Error('literal differs');
if(JSON.stringify(fold.remap)!==JSON.stringify(JSON.parse(rd('map.json')).map))throw Error('map differs');
const out={sha256:createHash('sha256').update(literal).digest('hex'),states:fold.table.length/2,steps:sim.steps,onlySwappedEQ:true,allRecordLengthsUnchanged:true,fullWindows:checkBinary(h.wide,h.binary),glue:checkGlue(vm,h),badGlue:badGlue(vm,h)};
writeFileSync(new URL('rebuild-receipt.json',dir),JSON.stringify(out,null,2)+'\n');console.log(JSON.stringify(out));
