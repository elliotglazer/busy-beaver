import {readFileSync,writeFileSync,readdirSync,statSync,cpSync,mkdirSync,existsSync} from 'node:fs';
import {resolve,join,relative,sep} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
const home=fileURLToPath(new URL('.',import.meta.url)),manifest='SHA256SUMS.txt';
function files(parent){return readdirSync(parent,{withFileTypes:true}).flatMap(e=>{const child=join(parent,e.name);if(e.isDirectory())return files(child);if(!e.isFile())throw Error('unexpected file kind');return [child];});}
const hash=f=>createHash('sha256').update(readFileSync(f)).digest('hex');
const paths=files(home).map(f=>relative(home,f).split(sep).join('/')).filter(n=>n!==manifest).sort();
const lines=paths.map(n=>hash(join(home,n))+'  '+n).join('\n')+'\n';
if(process.argv[2]==='--create'){writeFileSync(join(home,manifest),lines);console.log(paths.length+' files');}
else{if(lines!==readFileSync(join(home,manifest),'utf8'))throw Error('manifest does not match full packet');
 console.log('Manifest verified for '+paths.length+' files');
 if(process.argv[2]==='--replay'){
  if(!process.argv[3])throw Error('provide an empty scratch directory');
  const dest=resolve(process.argv[3]);if(existsSync(dest)&&readdirSync(dest).length)throw Error('scratch directory must be empty');
  mkdirSync(dest,{recursive:true});
  for(const name of ['backend','build.mjs','bytecode.mjs','pool-experiment.mjs','pool-semantic.mjs','pool-independent.mjs','loader.mjs','controls.mjs'])cpSync(join(home,name),join(dest,name),{recursive:true});
  for(const task of ['build.mjs','pool-semantic.mjs','pool-independent.mjs','controls.mjs']){
   const result=spawnSync(process.execPath,[join(dest,task)],{cwd:dest,encoding:'utf8'});
   if(result.status!==0)throw Error(task+' failed: '+result.stderr);}
  const products=['z1637.tm','pool-map.json','pool-mask.bin','winner.json','program.json','spec-flat.json','record-image.json','rule-image.bin','build-receipt.json','pool-semantic-receipt.json','pool-independent-mask.bin','pool-physical-receipt.json','negative-receipt.json'];
  for(const name of products)if(hash(join(home,name))!==hash(join(dest,name)))throw Error('fresh reproduction disagrees on '+name);
  console.log('Byte-identical fresh outputs: '+products.length);
 }else if(process.argv[2])throw Error('unknown option');}
