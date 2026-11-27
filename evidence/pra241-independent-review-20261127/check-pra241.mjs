import fs from 'node:fs';import path from 'node:path';import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
const packet=process.argv[2];if(!packet)throw Error('supply extracted packet directory');
const output=path.dirname(fileURLToPath(import.meta.url)),raw=n=>fs.readFileSync(path.join(packet,n)),sha=x=>createHash('sha256').update(x).digest('hex');
const manifest=JSON.parse(raw('MANIFEST.json'));for(const [n,v] of Object.entries(manifest.files)){const b=raw(n);if(b.length!==v.bytes||sha(b)!==v.sha256)throw Error('manifest mismatch '+n);}
function parse(n){const map=new Map();for(const x of raw(n).toString().split(/\r?\n/)){if(!x||x.startsWith('#!'))continue;const m=/^(\d+) ([01]) ([01]) ([LR]) (\d+)$/.exec(x);
 if(!m)throw Error('bad action row');const key=2*Number(m[1])+Number(m[2]);if(map.has(key))throw Error('duplicate action');
 map.set(key,4*Number(m[5])+(m[4]==='R'?2:0)+Number(m[3]));}return map;}
const old=parse('pra243/native/machine.native.tm'),edit=parse('pra241/edited-native.tm'),dense=parse('pra241/machine.tm');
const changes=[...old.keys()].filter(k=>old.get(k)!==edit.get(k)).sort((a,b)=>a-b);
const expected=[1038,1154,1155,1156,1157,2614];
if(changes.join()!==expected.join()||edit.size!==486||dense.size!==482)throw Error('wrong edit domain');
const copyMap=new Map([[74,0],[254,241]]),queue=[74];for(let j=0;j<queue.length;j++){const q=queue[j];
 for(let bit=0;bit<2;bit++){const a=edit.get(2*q+bit),b=dense.get(2*copyMap.get(q)+bit);
   if(a%4!==b%4)throw Error('write or move mismatch');
   if(copyMap.has(a>>2)){if(copyMap.get(a>>2)!==(b>>2))throw Error('inconsistent control');}
   else{if((b>>2)===241)throw Error('spurious halt');copyMap.set(a>>2,b>>2);queue.push(a>>2);}
 }}
if(queue.length!==243||new Set(copyMap.values()).size!==242)throw Error('control coverage');
const classes=new Map();for(const [q,v] of copyMap){let a=classes.get(v)??[];a.push(q);classes.set(v,a);}
const folds=[...classes].filter(([v,a])=>a.length>1);
const cells=(i,padding,values)=>{const p=rows[i][0];let t=new Set([-1]),x=0;for(const d of p){if(d==='1')t.add(x);x++;}
 x=64+padding;t.add(x++);for(const v of values){x++;for(let j=0;j<=v;j++)t.add(x++);}return t;};
const rows=JSON.parse(raw('pra243/native/source.sites.json')),reg=[6,2,0,4,3,7,8,5,1],lookup=new Map();
function locate(a){if(lookup.has(a))return lookup.get(a);let i=rows.findIndex(([p])=>p.startsWith(a)||(a.startsWith(p)&&/^0*$/.test(a.slice(p.length))));if(i<0)throw Error('bad destination');lookup.set(a,i);return i;}
function cut(s,d,k){if(k===0)return s;for(let j=s.length-1;j>=0;j--)if(s[j]===d&&--k===0)return s.slice(0,j);throw Error('bad cut');}
function after(s){let j=s.lastIndexOf('0');if(j<0)throw Error('terminal carry');return locate(s.slice(0,j)+'1'+'0'.repeat(s.length-1-j));}
function same(t,h,w){if(t.size!==w.size)return false;for(const a of w)if(!t.has(a+h))return false;return true;}
const seen=new Map(changes.map(k=>[k,0])),stats={cases:0,concreteTrials:0,largestOld:0,largestNew:0,differentDurations:0},observed=new Set();
function run(machine,t,w,halt,edited){let h=0,q=84;for(let n=1;n<=20000;n++){
   const b=Number(t.has(h)),key=2*q+b,a=machine.get(key);if(a===undefined)throw Error('unexpected control '+q);
   if(edited&&seen.has(key))seen.set(key,seen.get(key)+1);
   if(a%2)t.add(h);else t.delete(h);h+=(a&2)?1:-1;q=a>>2;
   if(q===254){if(!halt)throw Error('false halt');return n;}
   if(!halt&&q===84&&same(t,h,w))return n;
 }throw Error('endpoint not reached');}
for(let i=0;i<rows.length;i++){const [s,op,k]=rows[i],field=reg[k];
 for(const zero of op==='CD'?[false,true]:[false]){stats.cases++;
   const halt=op==='CH',next=halt?-1:op==='CI'||(op==='CD'&&!zero)?after(s):op==='CD'?after(cut(s,'0',1)):op==='CB'?after(cut(s,'0',k)):locate(cut(s,'1',k));
   for(const [v,n,spare] of [[0,0,1],[1,13,3],[2,97,9]]){
     const values=Array.from({length:9+spare},(_,j)=>(3*j+i+v)%11);if(op==='CD')values[field]=zero?0:(i%7)+1;
     const start=cells(i,n,values),out=values.slice();let extra=0;
     if(op==='CI'){out[field]++;out.push(1);}if(op==='CD'&&!zero){out[field]--;extra=1;}
     const stop=halt?null:cells(next,n+extra,out);
     const a=run(old,new Set(start),stop,halt,false),b=run(edit,new Set(start),stop,halt,true);
     stats.concreteTrials++;stats.largestOld=Math.max(stats.largestOld,a);stats.largestNew=Math.max(stats.largestNew,b);if(a!==b)stats.differentDurations++;
   }
 }}
let boot=new Set(),q=74,h=0;for(let n=0;n<128704;n++){
 const b=Number(boot.has(h)),key=2*q+b;observed.add(key);const a=edit.get(key);if(a%2)boot.add(h);else boot.delete(h);h+=a&2?1:-1;q=a>>2;
}
const zeros=JSON.parse(raw('pra243/native/startup.json'));if(q!==84||h!==-2||!same(boot,h,new Set(zeros.complete_frame.relative_ones)))throw Error('wrong startup');
if(![...seen.values()].every(x=>x>0))throw Error('untested modified row');
const result={archiveManifest: Object.keys(manifest.files).length,table:sha(raw('pra241/machine.tm')),edited:sha(raw('pra241/edited-native.tm')),
 old:sha(raw('pra243/native/machine.native.tm')),source:sha(raw('pra243/native/source.sites.json')),checker:sha(raw('pra241/check.py')),tex:sha(raw('pra241/pra241.tex')),folds,edits:changes.map(k=>({q:k>>1,bit:k%2,from:old.get(k),to:edit.get(k),hits:seen.get(k)})),startupSteps:128704,startupOnes:boot.size,startupReads:observed.size,...stats};
fs.writeFileSync(path.join(output,'pra241-independent.json'),JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify(result));
