const fs=require('fs'),path=require('path'),crypto=require('crypto');
const base=path.join(__dirname,'../../machines/pa184');
const text=name=>fs.readFileSync(path.join(base,name),'utf8');
const pins=JSON.parse(text('manifest.json'));
for(const f of pins.inputs)if(crypto.createHash('sha256').update(text(f.file)).digest('hex')!==f.sha256)throw Error(f.file);
const source=text('verify.cjs').split("const auditPA184 = ")[1].split("\n};\n")[0]+'\n}';
const end=source.indexOf('  check(used.size===372');
const exportCode=`
 const registry=[...used].sort((a,b)=>a-b).map(a=>{const r=pre[a>>1][a%2];return [a>>1,a%2,r.w,r.d,r.n]});
 return {rows:registry,engine,caseCount:cases.length,edges,boot:preBoot,layout:name};}`;
const core=source.slice(0,end);
const results=[];
for(let mask=0;mask<8;mask++){
 const name='variant-'+mask;
 let fn=core;
 ['[97,196]','[76,109]','[123,199]'].forEach((key,i)=>{if(!(mask&(1<<i)))fn=fn.replace('for(const q of '+key+')','for(const q of [])')});
 try{
  const report=eval('('+fn+exportCode+')')(text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean'));
  fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify(report));
  results.push({mask,rows:report.rows.length});
 }catch(e){results.push({mask,rejected:e.message})}
}
fs.writeFileSync(path.join(__dirname,'variant-summary.json'),JSON.stringify(results,null,2));console.log(results)
