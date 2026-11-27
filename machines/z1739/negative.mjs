import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const file=fileURLToPath(new URL('physical.mjs',import.meta.url));
const result=spawnSync(process.execPath,[file,'--mutate'],{encoding:'utf8'});
if(result.status===0||!result.stderr.includes('Error: projected trace disagrees'))
  throw Error('literal write mutation was not rejected by its row equation');
console.log('Deliberately corrupted literal blank action rejected by the physical projection equation.');
