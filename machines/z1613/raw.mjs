import fs from 'node:fs';
import {makeVM} from '../z1618-20261127/search.mjs';
import {headerMachine} from '../z1618-20261127/backend/research/header.mjs';
import {denseLoader} from '../z1618-20261127/loader.mjs';
const vm=makeVM(0,4);
const header=headerMachine(vm,'group','decode');
const raw=denseLoader(header.table,vm.initial,8).table;
fs.writeFileSync(new URL('raw.json',import.meta.url), JSON.stringify(Array.from(raw)));
