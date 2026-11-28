const fs=require('fs'),path=require('path');
const dir=path.join(__dirname,'../../machines/pa184'),read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inp=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const {preBoot,pre,engine,cases}=eval('('+checker.split('  check(used.size===372')[0]+'return {preBoot,pre,engine,cases};})')(...inp);
const variant=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json'))),stable=new Set(engine.flatMap(q=>[2*q,2*q+1]));
for(const c of cases)for(const a of c.out.arms)stable.add(a);
const want=preBoot.ones.map(x=>x-preBoot.h),summary=[];
for(let start=0;start<pre.length;start++){
 if(start===192||!pre[start])continue;
 let h=0,q=start;const ones=new Set(),used=new Set(stable);
 for(let i=0;i<=100000;i++){
  if(q===157&&want.length===ones.size&&want.every(x=>ones.has(h+x))){
   const swap=n=>n===start?0:n===0?start:n;
   const rows=[...used].map(a=>{const r=pre[a>>1][a%2];return [swap(a>>1),a%2,r.w,r.d,swap(r.n)]});
   const name='newstart-'+start;fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify({...variant,layout:name,rows,engine:engine.map(swap),start,steps:i,offset:h-preBoot.h}));
   summary.push({start,steps:i,offset:h-preBoot.h,used:used.size});break;
  }
  if(q===192)break;
  const b=ones.has(h)?1:0,r=pre[q]?.[b];if(!r)break;
  used.add(2*q+b);if(r.w)ones.add(h);else ones.delete(h);h+=r.d;q=r.n;
 }
}
fs.writeFileSync(path.join(__dirname,'newstart-summary.json'),JSON.stringify(summary,null,2));console.log(summary);
const catalog=new Map(),map=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.map')));
const raw=new Map(variant.rows.map(r=>[r[0]*2+r[1],r]));
const eq=(x,y)=>x[2]===y[2]&&x[3]===y[3]&&map[x[4]]===map[y[4]];
for(const arm of preBoot.arms){
 if(stable.has(arm))continue;
 const q=arm>>1,b=arm%2,z=raw.get(2*q+1-b);
 for(const row of variant.rows){
  const [s,bit,w,d,n]=row,y=raw.get(2*s+1-b);
  if(bit!==b||map[q]===map[s]||(z&&y&&!eq(z,y)))continue;
  if(eq(raw.get(arm),row))continue;
  catalog.set([arm,w,d,n].join(','),{arm,w,d,n});
 }
}
const accepted=[],histogram={};
for(const [id,edit] of [...catalog.values()].entries()){
 const {arm,w,d,n}=edit,old=pre[arm>>1][arm%2];pre[arm>>1][arm%2]={...old,w,d,n};
 let h=0,q=0,outcome='limit';const ones=new Set(),used=new Set(stable);
 for(let i=0;i<=60000;i++){
  if(q===157&&want.length===ones.size&&want.every(x=>ones.has(h+x))){
   const rows=[...used].map(a=>{const r=pre[a>>1][a%2];return [a>>1,a%2,r.w,r.d,r.n]});
   const name='bootmerge-'+id;fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify({...variant,rows,edit,steps:i,offset:h-preBoot.h}));
   accepted.push({id,edit,steps:i,offset:h-preBoot.h,used:used.size});outcome='accepted';break;
  }
  if(q===192){outcome='halt';break;}
  const b=ones.has(h)?1:0,r=pre[q]?.[b];if(!r){outcome='missing';break;}
  used.add(2*q+b);if(r.w)ones.add(h);else ones.delete(h);h+=r.d;q=r.n;
 }
 histogram[outcome]=(histogram[outcome]||0)+1;pre[arm>>1][arm%2]=old;
}
fs.writeFileSync(path.join(__dirname,'bootmerge-summary.json'),JSON.stringify({count:catalog.size,histogram,accepted},null,2));
console.log(catalog.size,histogram);
const startupOnly=variant.rows.map(r=>r[0]).filter((q,i,a)=>a.indexOf(q)===i&&!stable.has(q*2)&&!stable.has(q*2+1));console.log('startup exclusive',startupOnly);
console.log('boot-only rows',variant.rows.filter(r=>!stable.has(r[0]*2+r[1])).map(r=>r.slice(0,2)), 'no-zero',variant.rows.filter(r=>r[1]===1&&!stable.has(r[0]*2)).map(r=>r[0]));
