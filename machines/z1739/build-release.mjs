import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {zRules} from './frozen/rules.mjs';
import {reorder,frequencyOrder} from './frozen/stored.mjs';
import {checkLoader,checkBinary} from './frozen/verify.mjs';
import {headerMachine} from './frozen/research/header.mjs';
import {checkGlue,badGlue} from './frozen/research/check-glue.mjs';
import {cover,foldPartial} from './frozen/research/partial.mjs';
import {build} from './codec.mjs';
const dir=new URL('.',import.meta.url),save=(n,obj)=>writeFileSync(new URL(n,dir),JSON.stringify(obj,null,2)+'\n');
const spec=zRules();
if(JSON.stringify(spec)!==JSON.stringify(JSON.parse(readFileSync(new URL('frozen/rules.json',dir)))))throw Error('rule source mismatch');
const base=build(spec,0,{pooled:true,dictionary:['00101']}),vm=reorder(base,frequencyOrder(base)),h=headerMachine(vm,'group','decode'),width=14;
const cov=cover(vm,h,width),variants=[false,true].map(rev=>foldPartial(cov.table,cov.mask,rev)).sort((a,b)=>a.table.length-b.table.length);
const best=variants[0],t=best.table,n=t.length/2;
const text=Array.from(t,(a,i)=>[i>>1,i%2,a%2,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
const filename='z'+n+'.tm';writeFileSync(new URL(filename,dir),text);
writeFileSync(new URL('pool-certificate.json',dir),JSON.stringify({filename,raw:cov.table.length/2,final:n,width,map:best.remap})+'\n');
save('program.json',{order:vm.order,program:vm.program,start:vm.start,stacks:vm.stacks});
save('coding.json',{codes:base.codes,records:base.records});
writeFileSync(new URL('rule-image.bin',dir),Buffer.from(base.romBits));
const sha=createHash('sha256').update(text).digest('hex'),valid=checkGlue(vm,h);
const result={filename,states:n,sha,rows:t.length,ruleCount:spec.rules.length,program:vm.program.length,stacks:vm.stacks,romBits:vm.romBits.length,
 headerWidth:h.width,rawBody:h.table.length/2,loader:cov.loader.offset,loaderWidth:width,blocks:cov.loader.blocks,padding:cov.loader.pad,
 raw:cov.table.length/2,alternate:variants[1].table.length/2,startup:checkLoader(cov.loader,vm),
 fullWindows:checkBinary(h.wide,h.binary),glue:valid,mutatedGlueFailures:badGlue(vm,h),masked:cov.stats};
if(n!==1739||sha!=='a9719f8ac8610823312d968a29fcd5e55746cf2ab5b833d3c0a05b3537fe6fbd')throw Error('published object mismatch');
save('release-receipt.json',result);console.log(JSON.stringify(result));

