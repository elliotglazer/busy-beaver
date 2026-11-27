import {spawnSync} from 'node:child_process';
import {writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
const p=spawnSync(process.execPath,[fileURLToPath(new URL('independent.mjs',import.meta.url)),'--mutate'],{encoding:'utf8'});
if(p.status===0||!p.stderr.includes('projected trace disagrees'))throw Error('corrupted first write was not rejected');
const out={mutation:'first write bit',rejected:true,reason:'projected trace disagrees'};
writeFileSync(new URL('corruption-receipt.json',import.meta.url),JSON.stringify(out,null,2)+'\n');console.log(JSON.stringify(out));