const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184');
const text=n=>fs.readFileSync(path.join(dir,n),'utf8');
const inputs=[text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean')];
const checker=text('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const prefix='101010011';
const {paths,slots,tokens}=JSON.parse(fs.readFileSync(path.join(__dirname,'decoder-prefix.json')));
const compressed=new Map();
for(const [p,q] of Object.entries(paths)){
 if(!p.startsWith(prefix))continue;
 const s=p.slice(prefix.length),idx=slots.flatMap((v,k)=>v.startsWith(s)?[k]:[]);
 // Both reserved physical groups have complete address subtrees.
 if(!idx.length||!['0','10'].some(u=>s.startsWith(u)))continue;
 const block={q,word:idx.map(i=>tokens[i]),tails:idx.map(i=>slots[i].slice(s.length))};
 compressed.set(JSON.stringify(block),block);
}
const library=[...compressed.values()];
const checkBase=checker.slice(0,checker.indexOf('  check(used.size===372'))
 .replace('const slots=', 'const oldSlots=').replace('  const tokens=', '  const slots=oldSlots.map((s,i)=>layout[i]);\n  const tokens=')
 .replace('  const chainI=', `for(const [q,left,right] of switches)pre[q]=[right,left].map((n,b)=>({q,b,w:b,d:-1,n})); const chainI=`);
const exported=`const rows=[...used].sort((a,b)=>a-b).map(a=>{const r=pre[a>>1][a%2];return [a>>1,a%2,r.w,r.d,r.n]});return {rows,engine,caseCount:cases.length,edges,boot:preBoot,layout:name};}`;
const replayBody=fs.readFileSync(path.join(__dirname,'replay.cjs'),'utf8').split('const extension=\x60')[1].split('\x60;')[0];
const proposals=[],summary={};
for(const cfg of [{s:'0',old:[195,194,193],parent:183,side:0},{s:'101110',old:[197,196],parent:198,side:0},{s:'10111',old:[198,197,196],parent:199,side:1},{s:'101',old:[200,199,198,197,196],parent:201,side:1}]){
 const {s,old,parent,side}=cfg,ids=slots.flatMap((v,i)=>v.startsWith(s)?[i]:[]);
 const word=ids.map(i=>tokens[i]),memo=new Map();
 function plans(a,b,count){
  const key=[a,b,count].join(',');if(memo.has(key))return memo.get(key);
  const out=[];
  if(count===0){
   for(const block of library)if(block.word.length===b-a&&block.word.every((v,j)=>word[a+j]===v))out.push({q:block.q,tails:block.tails});
  }else for(let k=a+1;k<b;k++)for(let l=0;l<count;l++)for(const left of plans(a,k,l))for(const right of plans(k,b,count-l-1))out.push({left,right});
  memo.set(key,out);return out;
 }
 const inputRows=JSON.parse(fs.readFileSync(path.join(__dirname,'variant-7.json'))).rows;
 const pr=inputRows.find(([q,b])=>q===parent&&b===1-side);
 if(!pr||pr[2]!==1-side||pr[3]!==-1)continue;
 const counts=summary[s]={};
 for(let num=0;num<=Math.min(4,old.length);num++){
  const matches=plans(0,word.length,num);counts[num]=matches.length;
  // A canonical preorder assignment suffices for private switches.
  for(const tree of matches){
   const switches=[],tails=[];let index=0;
   function emit(node,p){if(!node.left){tails.push(...node.tails.map(t=>p+t));return node.q}
    const q=old[index++],left=emit(node.left,p+'0'),right=emit(node.right,p+'1');switches.push([q,left,right]);return q;}
   const root=emit(tree,s),layout=slots.slice();ids.forEach((id,j)=>layout[id]=tails[j]);
   const parentRows=[0,1].map(b=>inputRows.find(([q,r])=>q===parent&&r===b));
   if(parentRows.some(r=>!r||r[2]!==r[1]||r[3]!==-1))continue;
   const arms=parentRows.map(r=>r[4]);arms[1-side]=root;switches.push([parent,arms[1],arms[0]]);
   proposals.push({s,switches,layout});
  }
 }
}
console.log(summary,'candidates',proposals.length);
const ids=process.argv.slice(2).map(Number),report=[];
for(const [id,prop] of proposals.entries()){
 if(ids.length&&!ids.includes(id))continue;
 const {switches,layout,s}=prop,name='joint-'+id;
 try{const result=eval('('+checkBase+exported+')')(...inputs);
 fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify(result));
 const row={id,s,success:true,switches,layout};if(fs.existsSync(path.join(__dirname,name+'.tm')))row.replay=eval('('+checkBase+replayBody+')')(...inputs);report.push(row);
 }catch(e){report.push({id,s,reject:e.message});}
}
fs.writeFileSync(path.join(__dirname,ids.length?'joint-replay.json':'joint-summary.json'),JSON.stringify({summary,report},null,2));
console.log(report.reduce((a,r)=>(a[r.reject||'accepted']=(a[r.reject||'accepted']||0)+1,a),{}));

