import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
const src = path.resolve(process.argv[2]);
const {makeVM}=await import(pathToFileURL(path.join(src,'vm.mjs')));
const {headerMachine}=await import(pathToFileURL(path.join(src,'backend/research/header.mjs')));
const {denseLoader}=await import(pathToFileURL(path.join(src,'loader.mjs')));
const vm=makeVM(6,true);
const raw=denseLoader(headerMachine(vm,'group','decode').table,vm.initial,8).table;
const out=Buffer.alloc(raw.length*4);
raw.forEach((a,i)=>out.writeUInt32LE(a,4*i));fs.writeFileSync(process.argv[3],out);

