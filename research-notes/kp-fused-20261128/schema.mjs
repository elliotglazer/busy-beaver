import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {reorder,frequencyOrder} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/stored.mjs';
import {build} from '../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/bytecode.mjs';
const folder=new URL('.',import.meta.url);
const ruleBytes=readFileSync(new URL('rules.json',folder));
if(createHash('sha256').update(ruleBytes).digest('hex')!=='f68076af555832b78d6336bd014d97fd134bb7c588b462e6798d911d4d03824e')throw Error('rule digest');
const spec=JSON.parse(ruleBytes);
const receipt=JSON.parse(readFileSync(new URL('../compact-set-schemata-20261127/kp-schema-20261127/receipt.json',folder))).find(r=>r.variant==='open');
const tags=receipt.tags;
function bits(t){
 if(typeof t==='string')return [t];
 if(t[0]==='F'||t[0]==='Z')return [0];
 const a=[1,...Array.from(tags[t[0]],Number)];
 for(let i=1;i<t.length;i++){if(i+1<t.length)a.push(1);a.push(...bits(t[i]));}
 return a;
}
export function makeVM(m=0,flip=4){
 const opts=JSON.parse(readFileSync(new URL('settings.json',folder)));
 m=Number(process.env.KP_PHRASES ?? opts.m);flip=Number(process.env.KP_FLIP ?? opts.flip);
 const flat={goal:bits(spec.goal),rules:spec.rules.map(r=>({head:bits(r.head),premises:r.premises.map(bits)}))};
 const base=build(flat,m,{pooled:true,unary:true,keepPool:true,deferCursor:true,flip});
 const vm=reorder(base,frequencyOrder(base));
 if(!process.env.KP_TRIAL)writeFileSync(new URL('program.json',folder),JSON.stringify({tags,goal:flat.goal,codes:vm.codes,records:vm.records,initial:vm.initial,program:vm.program,stacks:vm.stacks,order:vm.order,start:vm.start,dispatch:vm.dispatch,reject:vm.reject,select:vm.select}));
 return vm;
}
