const fs=require('fs'),path=require('path');
const dir=path.join(__dirname,'../../machines/pa184');
const read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const corpus=eval('('+checker.split('  check(used.size===372')[0]+'return {cases,execute,pre,boot,preBoot,engine};})')(...inputs);
const {cases,execute,pre,boot,preBoot,engine}=corpus;
const m=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.map')));
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json'))).rows;
const raw=new Map(rows.map(([q,b,w,d,n])=>[2*q+b,[w,d,n]]));
const labels=Object.keys(m).map(Number).filter(q=>q!==192);
const paths=new Set(Object.values(JSON.parse(fs.readFileSync(path.join(__dirname,'decoder-prefix.json'))).paths));
const candidates=new Map();
for(const q of labels.filter(q=>paths.has(q)&&q!==157&&q!==0&&!engine.includes(q))){
 for(const t of labels.filter(t=>m[t]!==m[q])){
  const conflict=[0,1].filter(b=>{const x=raw.get(2*q+b),y=raw.get(2*t+b);return x&&y&&(x[0]!==y[0]||x[1]!==y[1]||m[x[2]]!==m[y[2]])});
  if(conflict.length!==1)continue;
  const b=conflict[0],x=raw.get(2*q+b),y=raw.get(2*t+b);
  if(x[0]!==y[0]||x[1]!==y[1])continue;
  for(const n of labels.filter(n=>m[n]===m[y[2]])){
   const k=[q,b,n].join(',');if(!candidates.has(k))candidates.set(k,{q,b,n,partners:[]});
   candidates.get(k).partners.push(t);
  }
 }
}
const report=[];
for(const c of candidates.values()){
 const {q,b,n}=c,arm=2*q+b,old=pre[q][b];
 const affected=cases.filter(k=>k.out.arms.includes(arm));
 pre[q][b]={...old,n};
 let passed=0,fail=null;
 try{
  for(const k of affected){
   const o=execute(pre,k.t,k.q,k.h,k.stop),v=k.out;
   if(o.q!==v.q||o.h!==v.h||o.t.some((x,i)=>x!==v.t[i]))throw Error('boundary mismatch');
   passed++;
  }
  const o=boot(pre);if(o.q!==preBoot.q||o.h!==preBoot.h||JSON.stringify(o.ones)!==JSON.stringify(preBoot.ones))throw Error('startup mismatch');
 }catch(e){fail=e.message}
 pre[q][b]=old;report.push({...c,affected:affected.length,passed,fail,firstFailedSite:passed<affected.length?affected[passed].site:null});
}
fs.writeFileSync(path.join(__dirname,'redirect-results.json'),JSON.stringify(report,null,2));
console.log(report.length,report.filter(c=>!c.fail).length,report.filter(c=>c.q===198&&c.partners.includes(195)));
const repairs=[];
for(const [q,n] of [[198,194],[195,197]]){
 const old=pre[q][1];pre[q][1]={...old,n};
 for(const b of [0,1]){
  const previous=pre[n][b],arms=[2*q+1,2*n+b];
  const affected=cases.filter(k=>arms.some(a=>k.out.arms.includes(a)));
  for(const w of [0,1])for(const d of [-1,1])for(const to of [...labels,192]){
   pre[n][b]={q:n,b,w,d,n:to};
   let passed=0,fail=null;
   try{
    for(const k of affected){
     const o=execute(pre,k.t,k.q,k.h,k.stop),v=k.out;
     if(o.q!==v.q||o.h!==v.h||o.t.some((x,i)=>x!==v.t[i]))throw Error('boundary mismatch');
     passed++;
    }
    const o=boot(pre);if(o.q!==preBoot.q||o.h!==preBoot.h||JSON.stringify(o.ones)!==JSON.stringify(preBoot.ones))throw Error('startup mismatch');
   }catch(e){fail=e.message}
   repairs.push({q,n,b,w,d,to,passed,affected:affected.length,fail});
  }
  pre[n][b]=previous;
 }
 pre[q][1]=old;
}
const finalists=repairs.filter(x=>!x.fail);
const stats=[198,195].flatMap(q=>[0,1].map(b=>{const entries=repairs.filter(x=>x.q===q&&x.b===b);return {q,b,tried:entries.length,best:entries.reduce((a,v)=>a.passed>=v.passed?a:v)}}));
fs.writeFileSync(path.join(__dirname,'redirect-repair.json'),JSON.stringify({stats,finalists},null,2));
console.log(stats,finalists.length);
