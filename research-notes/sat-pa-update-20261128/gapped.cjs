const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184'),read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const base=checker.split('  check(used.size===372')[0];
const {ctx,entry,returns,nextJump,windowFor,execute,pre,windows}=eval('('+base+'return {ctx,entry,returns,nextJump,windowFor,execute,pre,windows};})')(...inputs);
const {paths,slots,tokens}=JSON.parse(fs.readFileSync(path.join(__dirname,'decoder-prefix.json')));
const prefix='101010011',blocks=new Map(),fullslots=slots.map(x=>prefix+x);
for(const [p,q] of Object.entries(paths)){
 if(!p.startsWith(prefix+'0')&&!p.startsWith(prefix+'10'))continue;
 const ids=fullslots.flatMap((v,i)=>v.startsWith(p)?[i]:[]);
 if(!ids.length)continue;
 blocks.set(p,{q,ids,word:ids.map(i=>tokens[i]),tails:ids.map(i=>fullslots[i].slice(p.length))});
}
const siteFor=ctx.map(x=>fullslots.findIndex(p=>x.path.startsWith(p)));
const quick=(mod,layout)=>{
 const {a,n}=mod,r=pre[a>>1][a%2];pre[a>>1][a%2]={...r,n};
 const altered=new Map();
 try{
  for(let i=0;i<ctx.length;i++){
   const k=siteFor[i];if(k<0||layout[k]===fullslots[k])continue;
   altered.set(i,windowFor(layout[k]+ctx[i].path.slice(fullslots[k].length)));
  }
  const window=i=>altered.get(i)||windows[i],same=(x,y)=>x.every((v,j)=>v===y[j]);
  for(const [i,t] of altered){
   const gate=returns[i]!==undefined,stop=gate?'gate':ctx[i].op[0]==='halt'?'halt':'root';
   const o=execute(pre,t,157,38,stop);if(o.q!==entry[i].q)return 'selector';
   if(!gate&&stop==='root'&&!same(o.t,window(nextJump[i])))return 'jump';
   if(gate){o.t[0]=1;const dests=returns[i];for(let j=0;j<dests.length;j++){
    const q=dests.length===2&&j===0?129:117,out=execute(pre,o.t,q,1,'root');if(!same(out.t,window(dests[j])))return 'return';
   }}
  }
  return null;
 }catch(e){return e.message;}finally{pre[a>>1][a%2]=r;}
};
const check=base.replace('const slots=', 'const oldSlots=').replace('  const tokens=', '  const slots=layout.map(p=>p.slice(9));\n  const tokens=').replace('  const chainI=', "pre[mod.a>>1][mod.a%2].n=mod.n; const chainI=");
const export2=`const rows=[...used].map(a=>{const r=pre[a>>1][a%2];return [a>>1,a%2,r.w,r.d,r.n]});return {rows,engine,edges,caseCount:cases.length,boot:preBoot,layout:name};}`;
const dedup=new Set(),report=[],counts={};let tries=0,fast=0;
for(const [p,old] of blocks){
 if(old.ids.length<1)continue;
 const parent=paths[p.slice(0,-1)],arm=2*parent+1-Number(p.at(-1));
 if(!pre[parent]||pre[parent][arm%2].n!==old.q||pre[parent][arm%2].d!==-1)continue;
 for(const [,block] of blocks){
  if(block.word.length<=old.word.length||old.q===block.q)continue;
  let batch=0;const chosen=[];
  function go(i,last){
   if(batch>=300)return;
   if(i<old.word.length){for(let j=last;j<=block.word.length-(old.word.length-i);j++)if(block.word[j]===old.word[i]){chosen.push(j);go(i+1,j+1);chosen.pop();}return;}
   const layout=fullslots.slice();old.ids.forEach((k,j)=>layout[k]=p+block.tails[chosen[j]]);
   const mod={a:arm,n:block.q},key=JSON.stringify([mod,layout]);if(dedup.has(key))return;
   dedup.add(key);tries++;batch++;
   const reason=quick(mod,layout);if(reason){counts[reason]=(counts[reason]||0)+1;return;}
   fast++;
   const name='gapped-'+report.length;
   try{const result=eval('('+check+export2+')')(...inputs);fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify(result));report.push({name,mod,layout,success:true});}
   catch(e){report.push({name,mod,layout,reject:e.message});}
  }
  go(0,0);
 }
}
fs.writeFileSync(path.join(__dirname,'gapped-summary.json'),JSON.stringify({tries,fast,counts,report},null,2));console.log(tries,fast,counts,report.filter(r=>r.success).length);

