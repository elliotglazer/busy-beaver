import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {build,bytecode} from './bytecode.mjs';
import {reorder,frequencyOrder,blockLoader} from './backend/stored.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {cover,foldPartial} from './backend/research/partial.mjs';
import {checkGlue,badGlue} from './backend/research/check-glue.mjs';
import {checkLoader,checkBinary} from './backend/check-core.mjs';
const dir=new URL('.',import.meta.url),read=n=>readFileSync(new URL(n,dir));
const save=(n,x)=>writeFileSync(new URL(n,dir),JSON.stringify(x,null,2)+'\n');
const spec=JSON.parse(read('source/spec.json'));
const sourceHash=createHash('sha256').update(read('source/spec.json')).digest('hex');
if(sourceHash!=='68c9ea5307d243d81dd75496945ecfb73a73f3da39a35e46d0b09d7ecd690eaf')throw Error('ordinary EFA spec changed');
const base=build(spec,8,{pooled:true,unary:true,keepPool:true,deferCursor:true}),vm=reorder(base,frequencyOrder(base)),h=headerMachine(vm,'group','decode');
const prices=[];
for(let width=6;width<=24;width++)prices.push({width,full: blockLoader(h.quotient.table,vm.initial,width).table.length/2});
prices.sort((a,b)=>a.full-b.full);
const candidates=[];let winner;
for(const {width} of prices.filter(x=>x.width===14)){
 const cov=cover(vm,h,width);
 for(const reverse of [false,true]){
  const folded=foldPartial(cov.table,cov.mask,reverse);
  const result={width,reverse,states:folded.table.length/2,raw:cov.table.length/2,marked:cov.stats.marked};
  candidates.push(result);
  if(!winner||result.states<winner.result.states)winner={result,cov,folded};
 }
}
const {result,cov,folded}=winner,table=folded.table,filename=`efa${result.states}.tm`;
const literal=Array.from(table,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
writeFileSync(new URL(filename,dir),literal);
writeFileSync(new URL('rule-image.bin',dir),Buffer.from(base.romBits));
save('program.json',{order:vm.order,program:vm.program,start:vm.start,stacks:vm.stacks});
save('coding.json',{codes:base.codes,records:base.records,expanded:bytecode(spec,8,{pooled:true,unary:true,keepPool:true,deferCursor:true}).expanded});
save('certificate.json',{filename,raw:cov.table.length/2,final:result.states,width:result.width,reverse:result.reverse,map:folded.remap});
const totals=spec.rules.map(r=>[r.head,...r.premises].reduce((s,t)=>s+t.length,0));
const report={sourceHash,ruleCount:spec.rules.length,program:vm.program.length,stacks:vm.stacks,
 variables:base.variables,romBits:base.romBits.length,opcodeSymbols:Object.keys(base.codes).length,
 K:Math.max(...totals,spec.goal.length)+1,headerWidth:h.width,rawBody:h.table.length/2,
 loader:cov.loader.offset,loaderBlocks:cov.loader.blocks,loaderPadding:cov.loader.pad,
 ...result,filename,sha256:createHash('sha256').update(literal).digest('hex'),
 startup:checkLoader(cov.loader,vm),fullWindows:checkBinary(h.wide,h.binary),
 glue:checkGlue(vm,h),negativeGlue:badGlue(vm,h),coverage:cov.stats,prices,candidates};
save('build-receipt.json',report);console.log(JSON.stringify(report));
