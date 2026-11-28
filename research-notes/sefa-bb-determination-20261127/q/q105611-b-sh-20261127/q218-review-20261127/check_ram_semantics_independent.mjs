// Test-only prefix mode is an in-memory copy. Production remains pinned False.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const source=new URL('../q218-baseline-20261127/q_verifier_ram.json',import.meta.url);
const bytes=readFileSync(source);
const hash=createHash('sha256').update(bytes).digest('hex');
if(hash!=='28b437ca2a9a332139f7924564ebcda86b57786ba1725da0686979dd4da8dea8')throw Error('production pin mismatch');
const prod=JSON.parse(bytes),prefix=structuredClone(prod),main=prod.functions.find(f=>f.name===prod.entry);
const ix=main.code.length-3,guard=main.code[ix];
if(JSON.stringify(guard.slice(0,3))!==JSON.stringify(['eq','main.root','$c'+prod.falseId])||
 guard[3]!==ix+1||guard[4]!==ix+2||main.code[ix+1][0]!=='accept'||main.code[ix+2][0]!=='reject')
 throw Error('production target is not the exact final False guard');
if(!main.code.some(x=>x[0]==='set'&&x[1]===guard[2]&&x[2]===prod.falseId))throw Error('False constant unbound');
prefix.functions.find(f=>f.name===prefix.entry).code[ix]=['jmp',guard[3]];
function execute(spec,input){
 const regs=new Map(spec.registers.map(x=>[x,0n])),arrays=new Map(spec.arrays.map(x=>[x,[]]));
 const code=new Map(spec.functions.map(f=>[f.name,f.code]));
 const bits=input===0n?'':input.toString(2);
 regs.set('$n',BigInt(bits.length));
 const cap=1n<<BigInt(bits.length+spec.widthPadding);
 let fn=spec.entry,pc=0,cursor=0,steps=0,high=0;const calls=[];
 const r=x=>{if(!regs.has(x))throw Error('unknown register');return regs.get(x)};
 const put=(x,v)=>{if(v<0n||v>=cap)throw Error('word width violated');regs.set(x,v);high=Math.max(high,v.toString(2).length)};
 for(;;){
  if(++steps>10000000)throw Error('test budget');
  const op=code.get(fn)[pc++];if(!op)throw Error('invalid PC');
  const [tag,a,b,c,d]=op;
  switch(tag){
   case 'set':put(a,BigInt(b));break;
   case 'mov':put(a,r(b));break;
   case 'inc':put(a,r(a)+1n);break;
   case 'dec':if(r(a)===0n)return {accepted:false,steps,high};put(a,r(a)-1n);break;
   case 'add':put(a,r(b)+r(c));break;
   case 'sub':if(r(b)<r(c))return {accepted:false,steps,high};put(a,r(b)-r(c));break;
   case 'shl':put(a,2n*r(a)+BigInt(b));break;
   case 'eq':pc=r(a)===r(b)?c:d;break;
   case 'lt':pc=r(a)<r(b)?c:d;break;
   case 'jmp':pc=a;break;
   case 'get':{const arr=arrays.get(a),idx=r(b);if(idx>=BigInt(arr.length))return {accepted:false,steps,high};put(c,arr[Number(idx)]);break}
   case 'push':arrays.get(a).push(r(b));break;
   case 'pop':{const arr=arrays.get(a);if(!arr.length)return {accepted:false,steps,high};put(b,arr.pop());break}
   case 'clear':arrays.set(a,[]);break;
   case 'empty':pc=arrays.get(a).length?c:b;break;
   case 'bit':if(cursor>=bits.length)return {accepted:false,steps,high};pc=bits[cursor++]==='0'?a:b;break;
   case 'input_empty':pc=cursor===bits.length?a:b;break;
   case 'call':calls.push([fn,pc]);fn=a;pc=0;break;
   case 'return':if(!calls.length)throw Error('empty return');[fn,pc]=calls.pop();break;
   case 'reject':return {accepted:false,steps,high};
   case 'accept':return {accepted:true,steps,high};
   default:throw Error('unknown opcode '+tag);
  }
 }
}
const fs=JSON.parse(readFileSync(new URL('./ram_semantic_fixtures.json',import.meta.url))).fixtures;
let checks=0,maxSteps=0,positive=0;
for(const f of fs){
 const p=BigInt(f.code),a=execute(prod,p),b=execute(prefix,p);
 if(a.accepted!==f.production||b.accepted!==f.prefix)throw Error('semantic mismatch '+f.name);
 maxSteps=Math.max(maxSteps,a.steps,b.steps);checks+=2;if(b.accepted)positive++;
}
if(createHash('sha256').update(readFileSync(source)).digest('hex')!==hash)throw Error('production modified');
console.log(JSON.stringify({status:'PASS',cases:fs.length,executions:checks,positivePrefixes:positive,maxRamSteps:maxSteps,
 productionSha256:hash,productionTarget:'literal FALSE node '+prod.falseId,
 instrumentation:'in-memory copy replaces ONLY the last target guard by its success jump',
 scope:'Independent RAM interpreter and source fixtures; not physical binary compilation'}));
