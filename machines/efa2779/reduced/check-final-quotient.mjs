import {readFileSync} from 'node:fs';
import {compress} from '../rom/table.mjs';
const receipt=JSON.parse(readFileSync(new URL('partial-receipt.json',import.meta.url)));
const table=Int32Array.from(readFileSync(new URL(receipt.filename,import.meta.url),'utf8').trim().split('\n'),s=>{const [q,b,w,d,t]=s.split(' ');return 4*Number(t)+2*Number(d==='R')+Number(w)});
const seen=new Set([0]);for(const q of seen)for(const b of [0,1]){const t=table[2*q+b]>>>2;if(t!==table.length/2)seen.add(t)}
const c=compress(table);
console.log(JSON.stringify({states:table.length/2,graphReachable:seen.size,fullQuotient:c.table.length/2,rounds:c.rounds}));