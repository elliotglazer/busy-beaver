const fs=require('fs'),path=require('path'),crypto=require('crypto');
const driver=fs.readFileSync(path.join(__dirname,'rotate.cjs'),'utf8');
const setup=driver.slice(driver.indexOf('const base='),driver.indexOf('fs.writeFileSync'));
const kernel=driver.slice(driver.indexOf('const run='),driver.indexOf('const summary='));
const original=JSON.parse(fs.readFileSync(path.join(__dirname,'rotations.json')));
const main=`
const triples=side=>side===0?[['00','01','1'],['0','10','11']]:[['0','10','11'],['00','01','1']];
function rename(s,e){
 const [old,neo]=triples(e.side);
 for(let j=0;j<3;j++)if(s.startsWith(e.p+old[j]))return e.p+neo[j]+s.slice(e.p.length+old[j].length);
 return s;
}
const inputs=[text('inputs/zf192.tm'),JSON.parse(text('inputs/source.json')),text('inputs/Program.lean')];
const replayBody=fs.readFileSync(path.join(__dirname,'replay.cjs'),'utf8').split('const extension=\x60')[1].split('\x60;')[0];
const report=[],replayed=[];
for(const src of original.filter(x=>x.success)){
 const first=src.mods[0],paths={},prefix='101010011';
 for(const [key,v] of Object.entries(initial.paths)){
  if(key===first.p+first.side)continue;
  paths[rename(key,first)]=v;
 }
 paths[first.p+(1-first.side)]=first.child;
 const slots=initial.slots.map(s=>rename(prefix+s,first));
 for(const [p,q] of Object.entries(paths)){
  if(!p.startsWith(prefix)||slots.some(s=>p.startsWith(s)))continue;
  for(const side of [0,1]){
   const child=paths[p+side];
   if(child===undefined||q===child||slots.includes(p+side))continue;
   if(p===first.p&&side!==first.side)continue;
   const mods=[first,{p,q,child,side}],name='nested-'+src.i+'-'+report.length;
   try{
    const candidate=eval('('+run+export2+')')(...inputs);
    fs.writeFileSync(path.join(__dirname,name+'.json'),JSON.stringify(candidate));
    report.push({name,mods,success:true});
    if(fs.existsSync(path.join(__dirname,name+'.tm')))replayed.push(eval('('+run+replayBody+')')(...inputs));
   }catch(e){report.push({name,mods,reject:e.message})}
  }
 }
}
fs.writeFileSync(path.join(__dirname,'nested-summary.json'),JSON.stringify(report,null,2));
fs.writeFileSync(path.join(__dirname,'nested-replay.json'),JSON.stringify(replayed,null,2));
console.log('attempts',report.length,'accepted',report.filter(x=>x.success).map(x=>x.name),'replays',replayed);
`;
eval(setup+kernel+main);
