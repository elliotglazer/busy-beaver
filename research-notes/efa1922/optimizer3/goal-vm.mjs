import {readFileSync} from 'node:fs';
import {build} from './goal-bytecode.mjs';
import {reorder,frequencyOrder} from '../efa1988-20261127/backend/stored.mjs';
export const spec=JSON.parse(readFileSync(new URL('../efa1988-20261127/source/spec.json',import.meta.url)));
export function makeVM(m=6,unary=true){const b=build(spec,m,{pooled:true,unary,keepPool:true,deferCursor:true,goalRecord:true});return reorder(b,frequencyOrder(b));}
