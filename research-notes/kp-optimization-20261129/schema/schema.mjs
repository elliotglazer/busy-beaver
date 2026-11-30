import {readFileSync} from 'node:fs';
import {reorder,frequencyOrder} from '../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/stored.mjs';
import {build} from '../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/bytecode.mjs';
import {rules} from './rules.mjs';
const receipts=JSON.parse(readFileSync(new URL('../../compact-set-schemata-20261127/kp-schema-20261127/receipt.json',import.meta.url)));
export const tags=receipts.find(r=>r.variant==='open').tags;
export function bits(t) {
  if(typeof t==='string') return [t];
  if(t[0]==='F'||t[0]==='Z') return [0];
  const out=[1,...Array.from(tags[t[0]],Number)];
  for(let i=1;i<t.length;i++){if(i+1<t.length)out.push(1);out.push(...bits(t[i]));}
  return out;
}
export function makeVM() {
  const spec=rules(process.env.KP_VARIANT);
  const flat={goal:bits(spec.goal),rules:spec.rules.map(r=>({head:bits(r.head),premises:r.premises.map(bits)}))};
  const base=build(flat,Number(process.env.KP_PHRASES??1),{pooled:true,unary:true,keepPool:true,deferCursor:true,flip:Number(process.env.KP_FLIP??5)});
  return reorder(base,frequencyOrder(base));
}
