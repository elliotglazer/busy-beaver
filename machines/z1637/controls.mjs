import {readFileSync,writeFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {makeVM} from './pool-experiment.mjs';
import {headerMachine} from './backend/research/header.mjs';
import {badGlue} from './backend/research/check-glue.mjs';
const vm=makeVM(0,true),header=headerMachine(vm,'group','decode');
const glue=badGlue(vm,header);
const tester=fileURLToPath(new URL('pool-independent.mjs',import.meta.url)),coupled=spawnSync(process.execPath,[tester,'--mutate'],{encoding:'utf8'});
if(coupled.status===0||!coupled.stderr.includes('projected trace disagrees'))throw Error('bad first write passed or wrong failure');
const pair=(t,g)=>(t+g)*(t+g+1n)/2n+g;
function unpack(z){let lo=0n,hi=1n;const tri=s=>s*(s+1n)/2n;while(tri(hi)<=z)hi*=2n;
 while(hi-lo>1n){const mid=(lo+hi)>>1n;if(tri(mid)<=z)lo=mid;else hi=mid;}
 const g=z-tri(lo);return [lo-g,g];}
function valid(table,bits,z){if(z<0n)return false;const [duration,g]=unpack(z),t=Number(duration),n=table.length/2;
 if(!Number.isSafeInteger(t))throw Error('test reference checker duration exceeds machine integer range');
 const W=2*t+1,headBits=Math.max(1,Math.ceil(Math.log2(W))),width=bits+headBits+W;
 if(g>=(1n<<BigInt((t+1)*width)))return false;
 const rows=g.toString(2).padStart((t+1)*width,'0');
 let q=0,h=t,tape='0'.repeat(W);
 for(let i=0;i<=t;i++){const step=rows.slice(i*width,(i+1)*width);
 if(parseInt(step.slice(0,bits),2)!==q||parseInt(step.slice(bits,bits+headBits),2)!==h||step.slice(bits+headBits)!==tape)return false;
 if(i===t)return q===n;if(q>=n||h<0||h>=W)return false;
 const a=table[2*q+Number(tape[h])];tape=tape.slice(0,h)+String(a%2)+tape.slice(h+1);h+=a&2?1:-1;q=a>>>2;
 if(h<0||h>=W)return false;}return false;}
const src=readFileSync(new URL('z1637.tm',import.meta.url),'utf8').trimEnd().split('\n');
const tab=src.map((l,i)=>{const a=l.split(' ');if(Number(a[0])!==(i>>1)||Number(a[1])!==(i&1))throw Error('table order');
return Number(a[4])*4+2*(a[3]==='R')+Number(a[2]);});
const toy=[7,7],rows='0'+'01'+'000'+'1'+'10'+'010',toyH=pair(1n,BigInt('0b'+rows));
if(!valid(toy,1,toyH))throw Error('valid toy rectangle failed');
for(let j=0;j<rows.length;j++){const corrupted=BigInt('0b'+rows)^(1n<<BigInt(j));if(valid(toy,1,pair(1n,corrupted)))throw Error('one bit rectangle corruption passed');}
if(valid(tab,11,pair(0n,0n))||valid(toy,1,pair(1n,1n<<BigInt(rows.length))))throw Error('bad zero or oversize rectangle accepted');
const report={glueCorruptions:glue,firstLiteralWriteRejected:true,validToyHistory:true,singleBitCorruptions:rows.length,durationZeroRejected:true,oversizeRectangleRejected:true};
writeFileSync(new URL('negative-receipt.json',import.meta.url),JSON.stringify(report,null,2)+'\n');console.log(report);
