// Alternative donor. Its genuine first accepting trial is k=3.
import {headerMachine} from '../efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../efa1988-20261127/backend/stored.mjs';
const vm={stacks:2,start:0,program:[
  ['push',0,0,1],['pop',0,2,2,2],
  ['pop',1,3,4,5],['push',1,1,0],['push',1,1,0],
  ['pop',1,6,'HALT','HALT'],['push',1,1,7],['push',1,0,0],
]};
const h=headerMachine(vm,'group','carry');
const b=blockLoader(h.table,[1,1,1],3);
let q=0,pos=0;
const tape=new Set();
for(let t=0;t<b.steps;t++){
  const a=b.table[2*q+Number(tape.has(pos))];
  if(a&1)tape.add(pos);else tape.delete(pos);
  pos+=(a&2)?1:-1;q=a>>>2;
}
if(q!==b.offset+h.start) throw Error('loader exit');
console.log(JSON.stringify({packed:Array.from(b.table),home:pos,
  immutable:[...tape].filter(x=>x<pos-h.width-2).sort((a,b)=>a-b),
  header_width:h.width,last_address:h.addresses.indexOf(1),phase:b.offset+h.entry[2],
  stacks:2,slot:1,loader_steps:b.steps,states:b.table.length/2}));
