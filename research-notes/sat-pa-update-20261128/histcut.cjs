const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184');
const read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const preKernel=checker.split('  check(used.size===372')[0];
const spec=JSON.parse(fs.readFileSync(path.join(__dirname,'history-10.json')));
const kernel=preKernel.replace('  const chainI=',"for(const [q,b,w,d,n] of spec.rows){if(!pre[q])pre[q]=[];pre[q][b]={q,b,w,d,n};} const chainI=").replace("  const preBoot=","  const trace=[]; const preBoot=").replace("arms.add(q*2+b);","arms.add(q*2+b);if(tm===pre)trace.push(q*2+b);");const {cases,pre,preBoot,engine,execute,boot,trace}=eval('('+kernel+'return {cases,pre,preBoot,engine,execute,boot,trace};})')(...inputs);
const skip=new Set([...engine.flatMap(q=>[2*q,2*q+1])]);
const options=new Map();
for(const c of [{out:{arms:trace}},...cases]){
 const tr=c.out.arms;
 for(let i=0;i<tr.length;i++){
  const a=tr[i];if(skip.has(a)||(options.has(a)&&options.get(a).size===0))continue;
  let h=0;const before=new Map(),after=new Map(),here=new Set();
  for(let j=i;j<Math.min(tr.length,i+31);j++){
   const arm=tr[j],r=pre[arm>>1][arm%2];
   if(!before.has(h))before.set(h,arm%2);after.set(h,r.w);h+=r.d;
   if(j===i||Math.abs(h)!==1||[...before].some(([p,b])=>p!==0&&after.get(p)!==b))continue;
   here.add([after.get(0),h,r.n].join(','));
  }
  const common=options.get(a);options.set(a,common?new Set([...common].filter(k=>here.has(k))):here);
 }
}
const edits=[];
for(const [a,set] of options)for(const key of set){const [w,d,n]=key.split(',').map(Number),r=pre[a>>1][a%2];if(r.w!==w||r.d!==d||r.n!==n)edits.push({a,w,d,n});}
console.log('edits',edits.length);
const variant=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json'))),report=[];
function evaluate(mods,name){
 const saved=mods.map(({a})=>pre[a>>1][a%2]);
 for(const {a,w,d,n} of mods)pre[a>>1][a%2]={q:a>>1,b:a%2,w,d,n};
 try{
  const used=new Set(skip);let reduced=0;
  let q=0,h=0,bootSteps=0;const ones=new Set();
  for(;bootSteps<=44181;bootSteps++){
   if(q===preBoot.q&&h===preBoot.h&&ones.size===preBoot.ones.length&&preBoot.ones.every(x=>ones.has(x)))break;
   if(bootSteps===44181)throw Error('startup mismatch');
   const b=ones.has(h)?1:0,r=pre[q][b];used.add(2*q+b);if(r.w)ones.add(h);else ones.delete(h);q=r.n;h+=r.d;
  }
  for(const c of cases){
   const o=execute(pre,c.t,c.q,c.h,c.stop),v=c.out;
   if(o.q!==v.q||o.h!==v.h||o.t.some((b,i)=>b!==v.t[i]))throw Error('boundary mismatch');
   for(const a of o.arms)used.add(a);reduced+=v.steps-o.steps;
  }
  const rows=[...used].map(a=>{const r=pre[a>>1][a%2];return [a>>1,a%2,r.w,r.d,r.n]});
  fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify({...variant,layout:name,rows,mods,bootSteps}));
  return {name,mods,rows:rows.length,reduced,bootSteps};
 }catch(e){return {name,mods,reject:e.message};}finally{mods.forEach(({a},i)=>pre[a>>1][a%2]=saved[i]);}
}
for(const [i,edit] of edits.entries())report.push(evaluate([edit],'histcut-'+i));
fs.writeFileSync(path.join(__dirname,'histcut-summary.json'),JSON.stringify(report,null,2));
console.log('accepted',report.filter(r=>!r.reject).length);

if(process.argv.includes('--pairs')){
 const pairs=[];
 for(let i=0;i<edits.length;i++)for(let j=0;j<i;j++){
  if(edits[i].a===edits[j].a)continue;
  pairs.push(evaluate([edits[j],edits[i]],'histpair-'+pairs.length));
 }
 fs.writeFileSync(path.join(__dirname,'histpair-summary.json'),JSON.stringify(pairs,null,2));
 console.log('pairs',pairs.length,'accepted',pairs.filter(r=>!r.reject).length);
}

const obligatory=new Set(skip);
for(const c of [{out:{arms:trace}},...cases]){
 const tr=c.out.arms;let until=-1;
 for(let i=0;i<tr.length;i++){
  const a=tr[i];if(i>until)obligatory.add(a);
  if(!edits.some(e=>e.a===a))continue;
  let h=0;const before=new Map(),after=new Map();
  for(let j=i;j<Math.min(tr.length,i+31);j++){
   const arm=tr[j],r=pre[arm>>1][arm%2],b=arm%2;
   if(!before.has(h))before.set(h,b);after.set(h,r.w);h+=r.d;
   if(j===i||Math.abs(h)!==1||[...before].some(([p,v])=>p!==0&&after.get(p)!==v))continue;
   if(edits.some(e=>e.a===a&&e.n===r.n&&e.d===h&&e.w===after.get(0)))until=Math.max(until,j);
  }
 }
}
const mandatory=[...obligatory].sort((a,b)=>a-b).map(a=>{
 const r=pre[a>>1][a%2];return {q:a>>1,b:a%2,choices:[[r.w,r.d,r.n],...edits.filter(e=>e.a===a).map(e=>[e.w,e.d,e.n])]};
});
fs.writeFileSync(path.join(__dirname,process.argv.includes('--history')?'history-options.json':'boot-options.json'),JSON.stringify(mandatory));
console.log('obligatory',mandatory.length,'controls',new Set(mandatory.map(r=>r.q)).size);

const causes=new Map();
function note(arm,keys){
 let old=causes.get(arm)||[];
 if(old.some(v=>v.every(x=>keys.includes(x))))return;
 old=old.filter(v=>!keys.every(x=>v.includes(x)));old.push(keys);causes.set(arm,old);
}
for(const arm of skip)note(arm,[]);
for(const c of [{out:{arms:trace}},...cases]){
 const tr=c.out.arms;let ends=[];
 for(let i=0;i<tr.length;i++){
  const a=tr[i];ends=ends.filter(x=>x.j>=i);note(a,[...new Set(ends.map(x=>x.k))].sort());
  if(!edits.some(e=>e.a===a))continue;
  let h=0;const before=new Map(),after=new Map();
  for(let j=i;j<Math.min(tr.length,i+31);j++){
   const arm=tr[j],r=pre[arm>>1][arm%2],b=arm%2;
   if(!before.has(h))before.set(h,b);after.set(h,r.w);h+=r.d;
   if(j===i||Math.abs(h)!==1||[...before].some(([p,v])=>p!==0&&after.get(p)!==v))continue;
   const e=edits.find(x=>x.a===a&&x.n===r.n&&x.d===h&&x.w===after.get(0));if(e)ends.push({j,k:[a,e.w,e.d,e.n].join(',')});
  }
 }
}
const conditional=[...causes].sort(([a],[b])=>a-b).map(([a,sets])=>{const r=pre[a>>1][a%2];return {q:a>>1,b:a%2,sets,choices:[[r.w,r.d,r.n],...edits.filter(e=>e.a===a).map(e=>[e.w,e.d,e.n])]};});
fs.writeFileSync(path.join(__dirname,'history-conditional.json'),JSON.stringify(conditional));
if(process.argv.includes('--witness')){
 const mods=JSON.parse(fs.readFileSync(path.join(__dirname,'conditional-183.json')))[0].options;
 const r=evaluate(mods,'historywitness-0');
 fs.writeFileSync(path.join(__dirname,'historywitness-summary.json'),JSON.stringify(r,null,2));console.log(r);
}
