const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184');
const read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const kernel=checker.split('  check(used.size===372')[0].replace('  const preBoot=','  const seq=[];\n  const preBoot=').replace('const preBoot=boot(pre),','const preBoot=boot(pre),').replace('arms.add(q*2+b);','arms.add(q*2+b);if(tm===pre)seq.push(q*2+b);');
const {cases,seq,engine,pre}=eval('('+kernel+'return {cases,seq,engine,pre};})')(...inputs);
const variant=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json')));
const follows=new Map();
for(const trace of [seq,...cases.map(c=>c.out.arms)])for(let i=1;i<trace.length;i++){
 const arm=trace[i-1],b=trace[i]%2;follows.set(arm,(follows.get(arm)||0)|(1<<b));
}
const groups=[];
for(const q of new Set(variant.rows.map(x=>x[0]))){
 if([0,157,...engine].includes(q))continue;
 const incoming=variant.rows.filter(r=>r[4]===q);
 const outs=variant.rows.filter(r=>r[0]===q);
 if(outs.length!==2||incoming.length<2)continue;
 for(const mask of [1,2]){
  const arms=incoming.filter(r=>r[0]!==q&&!engine.includes(r[0])&&follows.get(2*r[0]+r[1])===mask).map(r=>2*r[0]+r[1]);
  if(!arms.length)continue;
  groups.push({q,mask,arms});
 }
}
function create(mods,name){
 const rows=[],clones=new Map(mods.map((m,i)=>[m.q,[[203+i,m.mask,m.arms]]]));
 const redirects=new Map(mods.flatMap((m,i)=>m.arms.map(a=>[a,203+i])));
 for(const [q,b,w,d,t] of variant.rows){
  const dest=redirects.get(q*2+b)??t;
  rows.push([q,b,w,d,dest]);
  for(const [clone,mask] of clones.get(q)||[])if(mask&(1<<b))rows.push([clone,b,w,d,dest]);
 }
 // Omit source arms unreachable from remaining entrances. Preserve all control
 // interface states and transitions whose predecessor belongs to the native engine.
 for(const m of mods)for(const b of [0,1]){
  const kept=variant.rows.filter(r=>r[4]===m.q&&!redirects.has(2*r[0]+r[1]));
  if(kept.some(r=>engine.includes(r[0])||!follows.has(2*r[0]+r[1])||(follows.get(2*r[0]+r[1])&(1<<b))))continue;
  const j=rows.findIndex(r=>r[0]===m.q&&r[1]===b);if(j>=0)rows.splice(j,1);
 }
 fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify({...variant,rows,layout:name}));
}
for(const [i,g] of groups.entries())create([g],'split-'+i);
fs.writeFileSync(path.join(__dirname,'split-groups.json'),JSON.stringify(groups));
console.log(groups.length);
const combined=[];
for(const g of groups){if(!combined.some(c=>c.q===g.q))combined.push(g);}
create(combined,'split-23');
console.log('combined',combined.length);
let current=variant.rows,streams=[seq,...cases.map(c=>c.out.arms)],next=203;
const origin=new Map(variant.rows.map(([q])=>[q,q]));
for(let depth=1;depth<=10;depth++){
 const observed=new Map();for(const tr of streams)for(let j=1;j<tr.length;j++)observed.set(tr[j-1],(observed.get(tr[j-1])||0)|(1<<(tr[j]%2)));
 const red=new Map(),copies=new Map();
 for(const q of new Set(current.map(r=>r[0]))){
  if([0,157,...engine].includes(q)||current.filter(r=>r[0]===q).length!==2)continue;
  const incoming=current.filter(r=>r[4]===q);
  const buckets=[[],[],[],[]];
  for(const r of incoming){const a=2*r[0]+r[1];buckets[engine.includes(r[0])||!observed.has(a)?3:observed.get(a)].push(a);}
  const groups=[3,1,2].filter(m=>buckets[m].length);
  if(groups.length<2)continue;
  for(const [i,m] of groups.entries()){
   const dest=i===0?q:next++;
   copies.set(dest,{q,mask:m});origin.set(dest,origin.get(q));for(const a of buckets[m])red.set(a,dest);
  }
 }
 if(!copies.size)break;
 const orig=current;
 current=[];
 for(const [q,b,w,d,n] of orig){
  const arm=q*2+b,to=red.get(arm)??n,alts=[...copies].filter(([k,v])=>v.q===q);
  if(alts.length===0)current.push([q,b,w,d,to]);
  for(const [k,v] of alts)if(v.mask&(1<<b))current.push([k,b,w,d,to]);
 }
 streams=streams.map(tr=>tr.map((a,j)=>2*(j===0?(a>>1):(red.get(tr[j-1])??(a>>1)))+(a%2)));
 const name='history-'+depth;
 fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify({...variant,rows:current,layout:name,origin:Object.fromEntries(origin)}));
 console.log(name,current.length,'rows',new Set(current.map(r=>r[0])).size,'roles');
}
