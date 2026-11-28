import {machine,mask} from './fusecal.mjs';
import {foldPartial} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/research/partial.mjs';
const best=Math.min(...[false,true].map(dir=>foldPartial(machine.table,mask,dir).table.length/2));
console.log(JSON.stringify({m:+process.env.KP_PHRASES,flip:+process.env.KP_FLIP,best}));
