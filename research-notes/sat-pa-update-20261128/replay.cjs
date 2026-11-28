const fs=require('fs'),path=require('path'),crypto=require('crypto');
const base=path.join(__dirname,'../../machines/pa184');
const text=n=>fs.readFileSync(path.join(base,n),'utf8');
const checker=text('verify.cjs').split('const auditPA184 = ')[1].split('\n};\n')[0];
const prefix=checker.split('  check(used.size===372')[0];
const extension=`
 const tab=parse(fs.readFileSync(path.join(__dirname,name+'.tm'),'utf8'));
 const map=JSON.parse(fs.readFileSync(path.join(__dirname,name+'.map'),'utf8')),n=tab.length;
 check(map[0]===0&&map[192]===n,'marked controls');
 for(const a of used){const q=a>>1,b=a%2,r=pre[q][b],s=tab[map[q]][b];check(r.w===s.w&&r.d===s.d&&map[r.n]===s.n,'projection');}
 for(const c of cases){const r=execute(tab,c.t,map[c.q],c.h,c.stop,map[157],n);check(r.q===map[c.out.q]&&r.h===c.out.h&&eq(r.t,c.out.t)&&r.steps===c.out.steps,'literal case');}
 const booted=boot(tab,n);check(booted.q===map[157]&&booted.h===preBoot.h&&eq(booted.ones,preBoot.ones),'literal startup');
 return {layout:name,states:n,sha256:crypto.createHash('sha256').update(fs.readFileSync(path.join(__dirname,name+'.tm'))).digest('hex'),cases:cases.length,edges,startup:44181,projection:used.size,engine:engine.length*2,head:booted.h,ones:booted.ones.length};}`;
const out=[];
for(let mask=0;mask<8;mask++){
 let name='variant-'+mask,fn=prefix;
 ['[97,196]','[76,109]','[123,199]'].forEach((k,i)=>{if(!(mask&(1<<i)))fn=fn.replace('for(const q of '+k+')','for(const q of [])')});
 out.push(eval('('+fn+extension+')')(text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean')));
}
fs.writeFileSync(path.join(__dirname,'replay.json'),JSON.stringify(out,null,2));console.log(out[7]);
