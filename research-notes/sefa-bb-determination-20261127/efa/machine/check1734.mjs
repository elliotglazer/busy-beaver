import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {machine,mask} from './fusecal.mjs';
const load=name=>readFileSync(new URL(name,import.meta.url));
const proof=JSON.parse(load('fusedcandidate-map.json'));
const literal=load('efa1734.tm').toString('ascii');
const rows=literal.trimEnd().split('\n'),n=machine.table.length/2,m=1734;
if(rows.length!==2*m||proof.length!==n||proof[0]!==0)throw Error('bounds');
const tab=rows.map((s,i)=>{const match=/^(\d+) ([01]) ([01]) ([LR]) (\d+)$/.exec(s);
if(!match||+match[1]!==i>>1||+match[2]!==i%2||+match[5]>m)throw Error('table syntax');
return 4*Number(match[5])+2*Number(match[4]==='R')+Number(match[3]);});
if(process.argv.includes('--corrupt'))tab[0]^=1;
const image=new Set();let checked=0,halts=0;
for(let i=0;i<mask.length;i++)if(mask[i]){const a=machine.table[i],q=proof[i>>1],t=a>>>2,next=t===n?m:proof[t];
if(!(Number.isInteger(q)&&q>=0&&q<m&&Number.isInteger(next)&&next>=0&&(next<m||t===n)))throw Error('image bounds');
if(tab[2*q+i%2]!==4*next+a%4)throw Error('literal transition mismatch '+i);
checked++;halts+=Number(t===n);image.add(q);}
if(image.size!==m||halts!==1)throw Error('coverage');
console.log(JSON.stringify({working:m,checked,halts,sha256:createHash('sha256').update(literal).digest('hex')}));



