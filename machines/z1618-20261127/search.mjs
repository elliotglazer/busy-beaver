import {writeFileSync,readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {zRules} from './backend/rules.mjs';
import {makeRomProgram} from './backend/stored.mjs';
import {build} from './bytecode.mjs';
import {reorder,frequencyOrder} from './backend/stored.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {cover,foldPartial} from './backend/research/partial.mjs';
import {denseLoader,replay} from './loader.mjs';
const dir=new URL('.',import.meta.url),named=zRules(),tokens=makeRomProgram(named).tokens;
export const spec={rules:named.rules.map(r=>({...r,head:tokens(r.head),premises:r.premises.map(p=>tokens(p))})),goal:tokens(named.goal)};
export function source(m,flip){return build(spec,m,{pooled:true,unary:true,keepPool:true,deferCursor:true,flip});}
export function makeVM(m,flip){const base=source(m,flip);return reorder(base,frequencyOrder(base));}
function price(){
 const ranks=[];
 for(let flip=0;flip<64;flip++){const vm=makeVM(0,flip),h=headerMachine(vm,'group','decode');
  for(const width of [6,7,8,9,10]){const c=denseLoader(h.table,vm.initial,width);
   ranks.push({m:0,flip,width,raw:c.table.length/2,engine:h.table.length/2,printer:c.printer,converter:c.converter,marker:c.stop});}}
 ranks.sort((a,b)=>a.raw-b.raw||a.flip-b.flip||a.width-b.width);
 const bestFirst=ranks.slice(0,16);bestFirst.push({...ranks.find(r=>r.flip===0&&r.width===8)});
 const prices=[];let winner;
 for(const ent of bestFirst){const {m,flip,width}=ent,vm=makeVM(m,flip),h=headerMachine(vm,'group','decode'),old=cover(vm,h,14),c=denseLoader(h.table,vm.initial,width),s=replay(c),mask=s.used;
  mask.set(old.mask.subarray(2*old.loader.offset),2*c.bodyOffset);
  const folds=[false,true].map(reverse=>({reverse,...foldPartial(c.table,mask,reverse)})).sort((a,b)=>a.table.length-b.table.length);
  const entry={...ent,vm:vm.program.length,rom:vm.romBits.length,steps:s.steps,final:folds[0].table.length/2,alternate:folds[1].table.length/2,reverse:folds[0].reverse};
  prices.push(entry);if(!winner||entry.final<winner.entry.final)winner={entry,fold:folds[0],mask};}
 const {entry,fold,mask}=winner,filename='z'+entry.final+'.tm',txt=Array.from(fold.table,(a,i)=>[i>>1,i&1,a&1,a&2?'R':'L',a>>>2].join(' ')).join('\n')+'\n';
 const report={filename,winner:entry,sha256:createHash('sha256').update(txt).digest('hex'),ranks,prices};
 writeFileSync(new URL(filename,dir),txt);writeFileSync(new URL('map.json',dir),JSON.stringify({entry,map:fold.remap,filename})+'\n');writeFileSync(new URL('mask.bin',dir),mask);writeFileSync(new URL('search-receipt.json',dir),JSON.stringify(report,null,2)+'\n');
 console.log(JSON.stringify({winner:entry,pin:report.sha256,baseline:prices.at(-1),folds:prices.map(p=>p.final)}));}
if(process.argv[1]?.endsWith('search.mjs'))price();
