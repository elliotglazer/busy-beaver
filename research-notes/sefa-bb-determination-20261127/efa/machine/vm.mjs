import {readFileSync} from 'node:fs';
import {build} from './bytecode.mjs';
import {reorder,frequencyOrder} from './backend/stored.mjs';
export const spec=JSON.parse(readFileSync(new URL('./source/spec.json',import.meta.url)));
export function makeVM(m=6,unary=true){const b=build(spec,m,{pooled:true,unary,keepPool:true,deferCursor:true,goalRecord:true,flip:256});return reorder(b,frequencyOrder(b));}
