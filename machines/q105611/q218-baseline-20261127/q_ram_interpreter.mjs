import {compile,runVm} from './q_ram_stack_compiler.mjs';
import {writeFileSync} from 'node:fs';
export function runRam(spec,p,{requireRefutation=true,limit=100000000}={}){
 const r=Object.fromEntries(spec.registers.map(k=>[k,0n])),a=Object.fromEntries(spec.arrays.map(k=>[k,[]]));
 const input=p===0n?[]:[...p.toString(2)].map(Number);r.$n=BigInt(input.length);
 const fs=new Map(spec.functions.map(f=>[f.name,f.code])),calls=[];
 let fn=spec.entry,ip=0,steps=0,at=0,maxArray=0;
 try {while(true){
  if(++steps>limit)throw Error('RAM step budget');
  const x=fs.get(fn)[ip++],op=x[0];
  if(op==='set')r[x[1]]=BigInt(x[2]);
  else if(op==='mov')r[x[1]]=r[x[2]];
  else if(op==='inc')r[x[1]]++;
  else if(op==='dec'){if(r[x[1]]===0n)return {accepted:false,steps,r,a};r[x[1]]--;}
  else if(op==='add')r[x[1]]=r[x[2]]+r[x[3]];
  else if(op==='sub'){if(r[x[2]]<r[x[3]])return {accepted:false,steps,r,a};r[x[1]]=r[x[2]]-r[x[3]];}
  else if(op==='shl')r[x[1]]=2n*r[x[1]]+BigInt(x[2]);
  else if(op==='eq')ip=r[x[1]]===r[x[2]]?x[3]:x[4];
  else if(op==='lt')ip=r[x[1]]<r[x[2]]?x[3]:x[4];
  else if(op==='jmp')ip=x[1];
  else if(op==='get'){const z=Number(r[x[2]]);if(z>=a[x[1]].length)return {accepted:false,steps,r,a};r[x[3]]=a[x[1]][z];}
  else if(op==='push')a[x[1]].push(r[x[2]]);
  else if(op==='pop'){if(!a[x[1]].length)return {accepted:false,steps,r,a};r[x[2]]=a[x[1]].pop();}
  else if(op==='clear')a[x[1]]=[];
  else if(op==='empty')ip=a[x[1]].length?x[3]:x[2];
  else if(op==='bit'){if(at===input.length)return {accepted:false,steps,r,a};ip=input[at++]?x[2]:x[1];}
  else if(op==='input_empty')ip=at===input.length?x[1]:x[2];
  else if(op==='call'){calls.push([fn,ip]);fn=x[1];ip=0;}
  else if(op==='return'){[fn,ip]=calls.pop();}
  else if(op==='reject')return {accepted:false,steps,r,a};
  else if(op==='accept')return {accepted:true,steps,r,a};
  else throw Error('bad RAM op '+op);
  if((steps&255)===0)maxArray=Math.max(maxArray,...Object.values(a).map(x=>x.length));
 }}catch(e){e.message+=' in '+fn+':'+(ip-1);throw e;}
}
