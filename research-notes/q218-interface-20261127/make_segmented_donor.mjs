// Emit a raw donor counter that halts when it first pops a nonempty candidate.
import {headerMachine} from '../efa1988-20261127/backend/research/header.mjs';
import {blockLoader} from '../efa1988-20261127/backend/stored.mjs';
const vm={stacks:2,start:0,program:[
  ['push',1,0,1],
  ['pop',1,2,2,2],
  ['pop',0,3,'HALT','HALT'],
  ['push',0,1,0],
]};
const h=headerMachine(vm,'group','carry');
const loaderWidth=2, built=blockLoader(h.table,[1,1,1],loaderWidth);
let q=0,pos=0;
const tape=new Set();
function tick(){
  const a=built.table[2*q+Number(tape.has(pos))];
  if(a&1)tape.add(pos);else tape.delete(pos);
  pos+=(a&2)?1:-1;q=a>>>2;
}
for(let t=0;t<built.steps;t++) tick();
if(q!==built.offset+h.start) throw Error('loader exit');
const home=pos, immutable=[...tape].filter(x=>x<home-h.width-2).sort((a,b)=>a-b);
console.log(JSON.stringify({packed:Array.from(built.table),home,immutable,header_width:h.width,
  last_address:h.addresses.indexOf(1),phase:built.offset+h.entry[2],stacks:2,slot:0,
  loader_steps:built.steps,states:built.table.length/2}));
