import {makeVM} from './vm.mjs';
import {headerMachine} from './backend/research/fused.mjs';
import {machine,mask} from './fusecal.mjs';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const receipt=JSON.parse(readFileSync('hill-winner.json'));
const swapped=receipt.layout-200;
const vm=makeVM(6,true);
const group=q=>{const [op,s,b]=vm.program[q];return (op==='pop'?'pop':'push'+b)+':'+s;};
const sorted=vm.program.map((_,i)=>i).sort((a,b)=>group(a).localeCompare(group(b))||a-b);
const expected=sorted.slice();
for(const j of [25,swapped])[expected[j],expected[j+1]]=[expected[j+1],expected[j]];
const h=headerMachine(vm,'group','decode');
if(expected.join(',')!==h.addresses.join(',')||new Set(h.addresses).size!==vm.program.length)throw Error('address permutation');
const literal=readFileSync('efa'+receipt.states+'.tm','ascii');
if(createHash('sha256').update(literal).digest('hex')!==receipt.sha256)throw Error('literal hash');
const remap=JSON.parse(readFileSync('hill-map.json'));
const lines=literal.trimEnd().split('\n'),m=receipt.states,n=machine.table.length/2;
if(lines.length!==2*m||remap.length!==n||remap[0]!==0)throw Error('dimensions');
const out=lines.map((line,i)=>{
 const match=/^(\d+) ([01]) ([01]) ([RL]) (\d+)$/.exec(line);
 if(!match||Number(match[1])!==(i>>1)||Number(match[2])!==i%2||Number(match[5])>m)throw Error('syntax '+i);
 return 4*Number(match[5])+2*Number(match[4]==='R')+Number(match[3]);
});
if(process.argv.includes('--bad-write'))out[0]^=1;
if(process.argv.includes('--bad-map'))remap[0]=m;
let checked=0,haltRows=0;const images=new Set();
for(let i=0;i<mask.length;i++)if(mask[i]){
 const act=machine.table[i],oldNext=act>>>2,v=remap[i>>1],w=oldNext===n?m:remap[oldNext];
 if(!Number.isInteger(v)||v<0||v>=m||!Number.isInteger(w)||w<0||w>m||(w===m)!==(oldNext===n))throw Error('image bounds '+i);
 if(out[2*v+i%2]!==4*w+act%4)throw Error('congruence '+i);
 checked++;haltRows+=Number(w===m);images.add(v);
}
if(images.size!==m||haltRows!==1)throw Error('coverage');
console.log(JSON.stringify({states:m,checked,haltRows,addresses:h.addresses.length,swaps:[25,swapped]}));
