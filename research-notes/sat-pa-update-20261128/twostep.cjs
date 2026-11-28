const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184'),read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const kernel=checker.split('  check(used.size===372')[0].replace('  const preBoot=','  const trace=[]; const preBoot=').replace('arms.add(q*2+b);','arms.add(q*2+b);if(tm===pre)trace.push(q*2+b);');
const {cases,pre,preBoot,engine,execute,trace}=eval('('+kernel+'return {cases,pre,preBoot,engine,execute,trace};})')(...inputs);
const variant=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json'))),skip=new Set(engine.flatMap(q=>[2*q,2*q+1]));
const index=new Map();
for(const [q,b,w,d,n] of variant.rows){const key=[b,w,d,n].join(','),bucket=index.get(key)||[];bucket.push(q);index.set(key,bucket);}
const candidates=new Map();
for(const c of [...cases,{out:{arms:trace},h:0,t:[]}]){
 const tr=c.out.arms,ones=new Set(c.t.flatMap((b,i)=>b?[i]:[]));let head=c.h;
 for(let i=0;i<tr.length;i++){
  const a=tr[i],first=pre[a>>1][a%2],orig=[first.w,first.d,first.n].join(','),old=candidates.get(a);
  if(!skip.has(a)&&(!old||old.size)){
   const local=new Set(),initial=new Map(),after=new Map(),neighbors=[Number(ones.has(head-1)),Number(ones.has(head+1))];let h=0;
   for(let j=i;j<Math.min(tr.length,i+26);j++){
    const arm=tr[j],b=arm%2,r=pre[arm>>1][b];
    if(!initial.has(h))initial.set(h,b);after.set(h,r.w);h+=r.d;
    for(const [k,d] of [-1,1].entries()){
     const w=after.get(0),neighbor=neighbors[k],wn=after.get(d)??neighbor;
     if([...initial].some(([p,v])=>p!==0&&p!==d&&after.get(p)!==v))continue;
     if(h===d&&wn===neighbor)local.add([w,d,r.n].join(','));
     if(j===i||Math.abs(h-d)!==1)continue;
     for(const mid of index.get([neighbor,wn,h-d,r.n].join(','))||[])local.add([w,d,mid].join(','));
    }
   }
   local.delete(orig);candidates.set(a,old?new Set([...old].filter(k=>local.has(k))):local);
  }
  if(first.w)ones.add(head);else ones.delete(head);head+=first.d;
 }
}
const edits=[...candidates].flatMap(([a,s])=>[...s].map(k=>{const [w,d,n]=k.split(',').map(Number);return {a,w,d,n}}));
console.log('edits',edits.length);
const body=fs.readFileSync(path.join(__dirname,'bootcut.cjs'),'utf8');
const evaluator=body.slice(body.indexOf('function evaluate'),body.indexOf('for(const [i,edit]'));
eval(evaluator+`
 const report=edits.map((e,i)=>evaluate([e],'twostep-'+i));
 fs.writeFileSync(path.join(__dirname,'twostep-summary.json'),JSON.stringify(report,null,2));
 console.log('accepted',report.filter(r=>!r.reject).length);
`);
const singles=new Map();
for(const r of variant.rows){const a=2*r[0]+r[1],orig={a,w:r[2],d:r[3],n:r[4]};singles.set(a,[orig,...edits.filter(e=>e.a===a)]);}
const ids=[...new Set(variant.rows.map(r=>r[0]))],map=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.map'))),target=new Map();
for(const [i,q] of ids.entries())for(const t of ids.slice(i+1)){
 if(map[q]===map[t])continue;
 const choices=[0,1].map(b=>{
  const a=singles.get(2*q+b),z=singles.get(2*t+b);if(!a||!z)return [[]];
  return a.flatMap((x,i)=>z.flatMap((y,j)=>x.w===y.w&&x.d===y.d&&(map[x.n]===map[y.n]||([q,t].includes(x.n)&&[q,t].includes(y.n)))?[[...(i?[x]:[]),...(j?[y]:[])]]:[]));
 });
 for(const l of choices[0])for(const r of choices[1]){
  const mods=[...l,...r].sort((a,b)=>a.a-b.a);if(mods.length<2)continue;
  target.set(JSON.stringify(mods),mods);
 }
}
const proposals=[...target.values()];
eval(evaluator+`
 const report=proposals.map((mods,i)=>evaluate(mods,'twojoin-'+i));
 fs.writeFileSync(path.join(__dirname,'twojoin-summary.json'),JSON.stringify(report,null,2));
 console.log('joint proposals',report.length,'accepted',report.filter(r=>!r.reject).length);
`);
