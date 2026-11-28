import {execFileSync} from 'node:child_process';
import {writeFileSync} from 'node:fs';
const results=[];
for(const m of [0,1,2])for(const flip of [0,1,2,3,4,5,6,7,8,12,16,24]){
 const out=execFileSync(process.execPath,['trial.mjs'],{encoding:'utf8',env:{...process.env,KP_TRIAL:'1',KP_PHRASES:String(m),KP_FLIP:String(flip)}});
 results.push(JSON.parse(out.trim()));
}
results.sort((a,b)=>a.best-b.best||a.m-b.m||a.flip-b.flip);
writeFileSync('search.json',JSON.stringify(results,null,2));
const {m,flip}=results[0];
writeFileSync('settings.json',JSON.stringify({m,flip})+'\n');
console.log(JSON.stringify(results.slice(0,4)));
