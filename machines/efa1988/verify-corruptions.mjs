import {spawnSync} from 'node:child_process';
import {writeFileSync} from 'node:fs';
const out=[];
for(const kind of ['write','move','target']){
 const p=spawnSync(process.execPath,[new URL('independent.mjs',import.meta.url).pathname.replace(/^\/(\w:)/,'$1'),'--mutate-'+kind],{encoding:'utf8'});
 if(p.status===0||!p.stderr.includes('projected trace disagrees'))throw Error('negative control failed: '+kind+' '+p.stderr);
 out.push({mutation:kind,rejected:true,reason:'projected trace disagrees'});
}
writeFileSync(new URL('corruption-receipt.json',import.meta.url),JSON.stringify(out,null,2)+'\n');console.log(JSON.stringify(out));