const fs=require('fs'),path=require('path'),crypto=require('crypto');
const dir=path.join(__dirname,'../../machines/pa184'),read=n=>fs.readFileSync(path.join(dir,n),'utf8');
const checker=read('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const inputs=[read('inputs/zf192.tm'),JSON.parse(read('inputs/source.json')),read('inputs/Program.lean')];
const {execute,parse,pre,preBoot,cases,engine,edges}=eval('('+checker.split('  check(used.size===372')[0]+'return {execute,parse,pre,preBoot,cases,engine,edges};})')(...inputs);
const name=process.argv[2],file=ext=>fs.readFileSync(path.join(__dirname,name+ext),'utf8'),meta=JSON.parse(file('.json')),map=JSON.parse(file('.map')),literal=file('.tm'),table=parse(literal);
const assert=(p,msg)=>{if(!p)throw Error(msg)};
assert(map[0]===0&&map[192]===table.length,'marked states');
for(const [q,b,w,d,n] of meta.rows){const r=table[map[q]][b];assert(r.w===w&&r.d===d&&r.n===map[n],'projected row')}
for(const q of engine)for(const b of [0,1]){const r=pre[q][b],t=table[map[q]][b];assert(r.w===t.w&&r.d===t.d&&map[r.n]===t.n,'native row')}
let steps=0;
for(const c of cases){
 const t=execute(table,c.t,map[c.q],c.h,c.stop,map[157],table.length),o=c.out;
 assert(t.q===map[o.q]&&t.h===o.h&&t.t.every((x,i)=>x===o.t[i]),'literal boundary '+c.site);steps+=o.steps-t.steps;
}
const ones=new Set();let h=0,q=0;
for(let i=0;i<meta.bootSteps;i++){const b=ones.has(h)?1:0,r=table[q][b];if(r.w)ones.add(h);else ones.delete(h);h+=r.d;q=r.n}
assert(h===preBoot.h&&q===map[preBoot.q]&&ones.size===preBoot.ones.length&&preBoot.ones.every(x=>ones.has(x)),'literal startup');
const out={name,states:table.length,sha256:crypto.createHash('sha256').update(literal).digest('hex'),cases:cases.length,edges,native:2*engine.length,startup:meta.bootSteps,head:h,ones:ones.size,caseStepsSaved:steps};
fs.writeFileSync(path.join(__dirname,name+'-replay.json'),JSON.stringify(out,null,2));console.log(out);
