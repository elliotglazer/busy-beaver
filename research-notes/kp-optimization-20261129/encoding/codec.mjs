import fs from 'node:fs';
import {build} from '../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/bytecode.mjs';
import {reorder,frequencyOrder} from '../../kp-z2-hulls-20261128/z2-membership/multicode/z1618-20261127/backend/stored.mjs';
export const readOld=n=>JSON.parse(fs.readFileSync(new URL('../../kp-fused-20261128/'+n,import.meta.url)));
export const spec=readOld('rules.json'),old=readOld('program.json');
const groups=[['I','A','M','E'],['N','Th','W','D','NF','Sub','BD','VS']];
const weights={},arity={};
for(const row of spec.rules)for(const t of [row.head,...row.premises])visit(t);
function visit(t){if(typeof t==='string')return;const [s,...a]=t;weights[s]=(weights[s]??0)+1;arity[s]=a.length;for(const x of a)visit(x);}
export function optimal(group,noise=0){
 const max=1<<group.length, wt=Array(max).fill(0), memb=Array.from({length:max},()=>[]);
 for(let i=1;i<max;i++)for(let j=0;j<group.length;j++)if(i&(1<<j)){
   const f=group[j];wt[i]+=weights[f]*(1+0.15*Math.sin(noise*(j+1)));memb[i].push(f);
 }
 const memo=new Map();
 function plan(mask,r,depth){
   const key=[mask,r,depth].join('/');
   if(memo.has(key))return memo.get(key);
   if(r<=0||depth===0)return [Infinity];
   const members=memb[mask],w=wt[mask];
   if(members.length===1){
     const f=members[0],k=arity[f];
     return [Math.abs(k-r)*w,{[f]:(k>r?'1':'0').repeat(Math.abs(k-r))}];
   }
   let best=[Infinity];
   function put(l,h){
     const [a,ls]=l,[b,rs]=h,c=w+a+b;
     if(c>=best[0])return;
     best=[c,Object.fromEntries([...Object.entries(ls).map(([s,v])=>[s,'0'+v]),...Object.entries(rs).map(([s,v])=>[s,'1'+v])])];
   }
   if(r>=2)for(let z=(mask-1)&mask;z;z=(z-1)&mask)put(plan(z,r-1,depth-1),plan(mask^z,r+1,depth-1));
   if(r<8)put([0,{}],plan(mask,r+1,depth-1));
   memo.set(key,best);return best;
 }
 return plan(max-1,1,9)[1];
}
export function getCodes(noise=0){return {Z:'0',F:'0',S:'10',...optimal(groups[0],noise),...optimal(groups[1],noise)};}
export function encode(t,codes){
 if(typeof t==='string')return [t];
 return [...codes[t[0]]].map(Number).concat(...t.slice(1).map(a=>encode(a,codes)));
}
export function makeVM(codes,m,flip) {
 const flat={goal:encode(spec.goal,codes),rules:spec.rules.map(r=>({head:encode(r.head,codes),premises:r.premises.map(t=>encode(t,codes))}))};
 const base=build(flat,m,{pooled:true,unary:true,keepPool:true,deferCursor:true,flip});
 return {...reorder(base,frequencyOrder(base)),constructorCodes:codes,goal:flat.goal};
}
