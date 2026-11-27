const fs=require('fs'),crypto=require('crypto'),path=require('path');
const root=path.resolve('..'),src=path.join(root,'q218-baseline-20261127'),out=path.resolve('research-notes/q-root-review-20261127');
const data=fs.readFileSync(path.join(src,'q_ordinary_search.tm'));const hash=crypto.createHash('sha256').update(data).digest('hex');
if(hash!=='7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590')throw Error('table changed');
const meta=JSON.parse(fs.readFileSync(path.join(src,'q_ordinary_search.metadata.json'))),N=105611,act=new Int32Array(2*N),seen=new Uint8Array(2*N);
for(const line of data.toString().trimEnd().split(/\r?\n/)){
 const a=line.split(' ');if(a.length!==5)throw Error('row format');let [q,b,w,move,n]=a;q=Number(q);b=Number(b);w=Number(w);n=Number(n);
 if(!Number.isInteger(q)||q<0||q>=N||!Number.isInteger(n)||n<0||n>N||![0,1].includes(b)||![0,1].includes(w)||!['L','R'].includes(move)||seen[2*q+b]++)throw Error('bad row');
 act[2*q+b]=4*n+(move==='R'?2:0)+w;
}
if(seen.some(x=>x!==1))throw Error('incomplete table');
const packed=JSON.parse(fs.readFileSync(path.join(src,'q_ordinary_search.actions.json')));if(packed.length!==act.length||packed.some((x,i)=>x!==act[i]))throw Error('packed actions mismatch');
const c=meta.canonical,off=1000000,tape=new Uint8Array(2000001);let q=0,p=off,steps=0,ones=0,min=0,max=0;
function step(){const a=act[2*q+tape[p]],w=a&1;ones+=w-tape[p];tape[p]=w;p+=(a&2)?1:-1;q=a>>>2;steps++;if(p<0||p>=tape.length||q===N)throw Error('unexpected bound/halt');min=Math.min(min,p-off);max=Math.max(max,p-off);}
function expected(k){const s=new Set(c.leftDebris);for(let j=0;j<c.headerWidth;j++)if((c.previousAddress>>j)&1)s.add(c.home-3-j);
 let at=c.home;for(let i=0;i<meta.stacks;i++){s.add(at+1);at+=2;if(i===c.candidateStack){let z=BigInt(k);while(z){s.add(at);if(z&1n)s.add(at+1);at+=2;z>>=1n;}}}s.add(at+1);return s;}
function exact(k){if(q!==c.control||p-off!==c.head)return false;const s=expected(k);return ones===s.size&&[...s].every(x=>tape[x+off]===1);}
while(steps<c.loadedZeroInitializerSteps)step();if(!exact(0))throw Error('canonical0 mismatch');
const checkpoints=[{candidate:0,time:steps,ones}];console.log(JSON.stringify({startup:steps,canonical_zero:true}));
const targetCycles=Number(process.argv[2]??0);
for(let k=1;k<=targetCycles;k++){
 const end=steps+1200000000;do{step();if(steps>end)throw Error('bounded root replay exhausted');}while(!exact(k));
 checkpoints.push({candidate:k,time:steps,ones});console.log(JSON.stringify({candidate:k,time:steps,ones}));
}
const result={scope:'literal startup and requested bounded rejecting phases only; no general correctness claim',table_sha256:hash,states:N,rows:2*N,all_rows_well_formed:true,packed_actions_equal:true,checkpoints,min_head:min,max_head:max};
fs.writeFileSync(path.join(out,'LITERAL-STARTUP-REPLAY.json'),JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({complete:true,steps}));
