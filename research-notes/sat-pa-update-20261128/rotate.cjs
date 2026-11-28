const fs=require('fs'),path=require('path'),crypto=require('crypto');
const base=path.join(__dirname,'../../machines/pa184');
const text=n=>fs.readFileSync(path.join(base,n),'utf8');
const checker=text('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const head=checker.split('  const chainI=')[0];
const initial=eval('('+head+`
 const descendants=new Map();
 for(const [k,slot] of slots.entries()) {
   const full='101010011'+slot;let q=157,good=true;
   for(const [i,ch] of [...full].entries()){
     const key=full.slice(0,i),b=1-Number(ch),row=pre[q][b];descendants.set(key,q);
     if(row.w!==b||row.d!==-1){good=false;break}q=row.n;
   }
   if(good)descendants.set(full,q);
 }
 return {paths:Object.fromEntries(descendants),slots,tokens};})`)(text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean'));
fs.writeFileSync(path.join(__dirname,'decoder-prefix.json'),JSON.stringify(initial,null,2));
console.log(initial.slots.length,Object.keys(initial.paths).length,initial.paths['101010011']);
const prefix='101010011', edits=[];
for(const [p,q] of Object.entries(initial.paths)){
 if(!p.startsWith(prefix)||initial.slots.some(s=>p.startsWith(prefix+s)))continue;
 for(const side of [0,1]){
  const child=initial.paths[p+side];
  if(child===undefined||q===child||initial.slots.includes(p.slice(prefix.length)+side))continue;
  edits.push({p,q,child,side});
 }
}
const candidates=edits.map(e=>[e]);
for(let i=0;i<edits.length&&candidates.length<140;i++)for(let j=i+1;j<edits.length&&candidates.length<140;j++){
 const a=edits[i],b=edits[j];
 if(!a.p.startsWith(b.p)&&!b.p.startsWith(a.p)&&new Set([a.q,a.child,b.q,b.child]).size===4)candidates.push([a,b]);
}
const run=checker.slice(0,checker.indexOf('  check(used.size===372'))
.replace('  ctx.sort(',`
  for(const {p,side} of mods){
   const old=side===0?['00','01','1']:['0','10','11'];
   const neo=side===0?['0','10','11']:['00','01','1'];
   for(const x of ctx)for(let i=0;i<3;i++)if(x.path.startsWith(p+old[i])){x.path=p+neo[i]+x.path.slice(p.length+old[i].length);break;}
  }
  ctx.sort(`)
.replace('  const chainI=',`
 for(const {q,child,side} of mods){
   const read=(s,l)=>{const x=pre[s][1-l];check(x.w===1-l&&x.d===-1,'nontransparent pivot');return x.n};
   const A=side===0?read(child,0):read(q,0),B=side===0?read(child,1):read(child,0),C=side===0?read(q,1):read(child,1);
   const put=(s,left,right)=>{pre[s]=[right,left].map((n,b)=>({q:s,b,w:b,d:-1,n}))};
   if(side===0){put(q,A,child);put(child,B,C)}else{put(q,child,C);put(child,A,B)}
 }
 const chainI=`);
const export2=`
 const rows=[...used].sort((a,b)=>a-b).map(a=>{const r=pre[a>>1][a%2];return [a>>1,a%2,r.w,r.d,r.n]});
 return {rows,engine,caseCount:cases.length,edges,boot:preBoot,layout:name};}`;
const summary=[];
for(const [i,mods] of candidates.entries()){
 const name='rotation-'+i;
 try{
 const result=eval('('+run+export2+')')(text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean'));
 fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify(result));summary.push({i,mods,success:true});
 }catch(e){summary.push({i,mods,reject:e.message})}
}
fs.writeFileSync(path.join(__dirname,'rotations.json'),JSON.stringify(summary,null,2));
console.log('rotations',summary.length,'accepted',summary.filter(s=>s.success).map(s=>s.i));
const replayBody=fs.readFileSync(path.join(__dirname,'replay.cjs'),'utf8').split('const extension=`')[1].split('`;')[0];
const replayResults=[];
for(const {i,mods,success} of summary){
 if(!success)continue;
 const name='rotation-'+i;
 if(!fs.existsSync(path.join(__dirname,name+'.tm')))continue;
 replayResults.push(eval('('+run+replayBody+')')(text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean')));
}
fs.writeFileSync(path.join(__dirname,'rotation-replay.json'),JSON.stringify(replayResults,null,2));
console.log(replayResults);
