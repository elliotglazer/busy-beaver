const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184'),read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const kernel=checker.split('  check(used.size===372')[0].replace('  const preBoot=','  const trace=[]; const preBoot=').replace('arms.add(q*2+b);','arms.add(q*2+b);if(tm===pre)trace.push(q*2+b);');
const {cases,pre,preBoot,engine,execute,trace}=eval('('+kernel+'return {cases,pre,preBoot,engine,execute,trace};})')(...inputs);
const variant=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json'))),skip=new Set(engine.flatMap(q=>[2*q,2*q+1])),map=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.map')));
const maxOld=14,maxNew=8,tapes=new Map(),states=[...new Set(variant.rows.map(r=>r[0]))],working=new Set(states);
const cutoff=Number(process.argv[2]||0);
for(const c of [...cases,{out:{arms:trace},h:0,t:[]}]){
 const tr=c.out.arms,ones=new Set(c.t.flatMap((b,i)=>b?[i]:[]));let head=c.h;
 for(let i=0;i<tr.length;i++){
  const a=tr[i],r=pre[a>>1][a%2];
  if(!skip.has(a)&&(a>>1)>=cutoff){
   let tape=0;for(let p=-14;p<=14;p++)if(ones.has(head+p))tape|=1<<(p+14);
   const key=tape*16+Math.min(maxOld,tr.length-i),set=tapes.get(a)||new Set();set.add(key);tapes.set(a,set);
  }
  if(r.w)ones.add(head);else ones.delete(head);head+=r.d;
 }
}
const edits=[];
for(const [a,set] of tapes){
 const q=a>>1,orig=pre[q][a%2];let opts=states.flatMap(n=>[-1,1].flatMap(d=>[0,1].flatMap(w=>w===orig.w&&n===orig.n&&d===orig.d?[]:[{a,w,d,n}]))); 
 for(const key of set){
  if(!opts.length)break;
  const t0=Math.floor(key/16),nsteps=key%16;
  const outcomes=new Set();let t=t0,h=14,state=q;
  for(let k=0;k<nsteps;k++){const b=(t>>>h)&1,r=pre[state][b];if(r.w!==b)t^=1<<h;h+=r.d;state=r.n;outcomes.add((t*32+h)*256+state);}
  opts=opts.filter(edit=>{
   let t=t0,h=14,q=a>>1;
   for(let k=0;k<maxNew;k++){
    const b=(t>>>h)&1,r=k===0?edit:pre[q]?.[b];if(!r)return false;
    if(r.w!==b)t^=1<<h;h+=r.d;q=r.n;
    if(outcomes.has((t*32+h)*256+q))return true;
    if(!working.has(q))return false;
   }return false;
  });
 }
 edits.push(...opts);
}
console.log('arms',tapes.size,'edits',edits.length);
const body=fs.readFileSync(path.join(__dirname,'bootcut.cjs'),'utf8');
const evaluator=body.slice(body.indexOf('function evaluate'),body.indexOf('for(const [i,edit]'));
eval(evaluator+`
 const report=edits.map((e,i)=>evaluate([e],'rejoin'+cutoff+'-'+i));
 fs.writeFileSync(path.join(__dirname,'rejoin'+cutoff+'-summary.json'),JSON.stringify(report));
 console.log('accepted',report.filter(r=>!r.reject).length);
`);
const report=JSON.parse(fs.readFileSync(path.join(__dirname,'rejoin'+cutoff+'-summary.json')));
const valid=report.filter(r=>!r.reject).map(r=>r.mods[0]);
const full=variant.rows.map(([q,b,w,d,n])=>({q,b,choices:[[w,d,n],...valid.filter(e=>e.a===2*q+b).map(e=>[e.w,e.d,e.n])] }));
fs.writeFileSync(path.join(__dirname,'rejoin'+cutoff+'-options.json'),JSON.stringify(full));
const elimStats=[],elimReport=[];
eval(evaluator+`
for(const target of states){
 if([0,157,...engine].includes(target))continue;
 const incoming=variant.rows.filter(r=>r[4]===target&&r[0]!==target);
 const arms=incoming.map(r=>r[0]*2+r[1]);
 if(!arms.length)continue;
 const sets=arms.map(a=>edits.filter(e=>e.a===a&&e.n!==target).sort((x,y)=>Number(valid.some(z=>JSON.stringify(z)===JSON.stringify(y)))-Number(valid.some(z=>JSON.stringify(z)===JSON.stringify(x)))));
 if(sets.some(s=>!s.length))continue;
 const count=sets.reduce((n,s)=>n*s.length,1);
 const stats={target,count,tested:0,passed:0};elimStats.push(stats);
 const rec=(pos,mods)=>{
  if(stats.tested>=200)return;
  if(pos<sets.length){for(const e of sets[pos])rec(pos+1,[...mods,e]);return;}
  if(mods.length<2)return;
  const name='eliminate-'+elimReport.length;
  const r=evaluate(mods,name);stats.tested++;if(!r.reject)stats.passed++;elimReport.push({...r,target});
 };rec(0,[]);
}
`);
fs.writeFileSync(path.join(__dirname,'eliminate-summary.json'),JSON.stringify({elimStats,elimReport}));
console.log('eliminations',elimStats,elimReport.length);
