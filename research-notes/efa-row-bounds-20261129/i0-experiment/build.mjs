import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {rankTheory} from './rank-source.mjs';
import {auditImage} from './audit.mjs';
import {zRules} from '../../../machines/z9677/rules.mjs';
import {wideMachine,binaryMachine,compress} from '../../../machines/z9677/table.mjs';
import {checkLogical,checkBinary,checkQuotient,checkLoader} from '../../../machines/z9677/verify.mjs';
const donor=new URL('../../../machines/z9677/',import.meta.url);
const stored=fs.readFileSync(new URL('stored.mjs',donor),'utf8');
const oldGroups="['I','A','M','E'],['Th','N','W','D','NF','VS','Sub']";
if(!stored.includes(oldGroups))throw Error('unexpected tag bank');
const sharedDefs=process.argv.includes('--shared-defs');
const treeNames=process.argv.includes('--tree-names');
const marked=process.argv.includes('--marked-chain');
const topLevels=process.argv.includes('--top-levels');
const upper=topLevels||process.argv.includes('--upper-chain');
if(upper&&marked)throw Error('Choose one chain encoding');
const chainChoice=upper||marked||process.argv.includes('--chain-choice');
if(chainChoice&&(!treeNames||process.argv[2]!=='rank'))throw Error('--chain-choice requires rank and --tree-names');
if(treeNames&&!sharedDefs)throw Error('--tree-names requires --shared-defs');
const compact=process.argv.includes('--compact');
if(sharedDefs&&!compact)throw Error('--shared-defs requires --compact');
const groups=sharedDefs?"['I','A','M','E','Rel'],['Th','N','W','D','NF','VS','Sub','Args','FreshArgs','SubArgs','Def']":
  "['I','A','M','E','Rel'],['Th','N','W','D','NF','VS','Sub','Args','FreshArgs','SubArgs']";
const src=stored.replace(oldGroups,groups)
.replace("'./program.mjs'",JSON.stringify(new URL('program.mjs',donor).href));
const packURL=new URL('./compact.mjs',import.meta.url).href;
const rawBranch="if(term[0]==='Pair'){out.push(1);tokens(term[1],out);tokens(term[2],out);return out}";
if(treeNames&&!src.includes('const raw=t=>'))throw Error('missing raw-tree insertion point');
const treeCompiler=treeNames?src.replace('const raw=t=>',rawBranch+'\n    const raw=t=>'):src;
const compiler=compact?treeCompiler.replace('image=packBits(romBits);','image=packIndexed(romBits);')+'\nimport {packIndexed} from '+JSON.stringify(packURL)+';':treeCompiler;
const {makeRomProgram,blockLoader,frequencyOrder}=await import('data:text/javascript;base64,'+Buffer.from(compiler).toString('base64'));
const spec=zRules();
const mk=(name,...a)=>[name,...a],num=n=>n?mk('S',num(n-1)):mk('Z');
// The leaf and ordered pairs enumerate all finite binary trees in increasing size.
const bySize=[[mk('Z')]],smallNames=[mk('Z')];
function label(i){
  if(!treeNames)return num(i);
  while(smallNames.length<=i){
    const size=bySize.length, layer=[];
    for(let left=0;left<size;left++)for(const x of bySize[left])for(const y of bySize[size-1-left])
      layer.push(mk('Pair',x,y));
    bySize.push(layer);smallNames.push(...layer);
  }
  return smallNames[i];
}
const [E,M,A,I,Th,W,N,D,NF,VS,Sub,Rel,Args,Fresh,SubArgs]=['E','M','A','I','Th','W','N','D','NF','VS','Sub','Rel','Args','FreshArgs','SubArgs'].map(s=>(...a)=>mk(s,...a));
const nil=mk('Z'),bot=mk('F'),neg=p=>I(p,bot),and=(p,q)=>neg(I(p,neg(q))),ex=(x,p)=>neg(A(x,neg(p)));
const cons=treeNames?(a,b)=>mk('Pair',a,b):M;
const add=(name,head,...premises)=>spec.rules.push({name,head,premises});
add('names-nil',Args(nil));
add('names-cons',Args(cons('x','t')),N('x'),Args('t'));
add('new-formula',W(Rel('id','t')),N('id'),Args('t'));
add('absent-args-nil',Fresh('x',nil));
add('absent-args-cons',Fresh('x',cons('y','t')),D('x','y'),Fresh('x','t'));
add('absent-new',NF('x',Rel('id','t')),Fresh('x','t'));
add('sub-args-nil',SubArgs('x','y',nil,nil));
add('sub-args-cons',SubArgs('x','y',cons('v','s'),cons('w','t')),VS('x','y','v','w'),SubArgs('x','y','s','t'));
add('sub-new',Sub('x','y',Rel('id','s'),Rel('id','t')),SubArgs('x','y','s','t'));
const each=(x,a,p)=>A(x,I(M(x,a),p)),some=(y,b,p)=>ex(y,and(M(y,b),p));
const [x,y,a,b,p]=['x','y','a','b','p'];
add('full-collection',Th(I(each(x,a,ex(y,p)),ex(b,each(x,a,some(y,b,p))))),
  N(x),N(y),N(a),N(b),W(p),D(x,y),D(x,a),D(x,b),D(y,a),D(y,b),D(a,b),NF(b,p));
const mode=process.argv[2]??'rank';
if(!['rank','direct'].includes(mode))throw Error('mode must be rank or direct');
const {defs,axiom,all,iff,app}=rankTheory(mode,sharedDefs,chainChoice,marked,upper,topLevels),ids=new Map();
if(sharedDefs){
  add('definition-forward',Th(I('u','v')),mk('Def','u','v'));
  add('definition-backward',Th(I('v','u')),mk('Def','u','v'));
}
function formula(t,env=new Map()){
  if(t.name){
    const vs=t.xs.map(x=>{if(!env.has(x))throw Error('free variable '+x);return label(env.get(x));});
    if(t.name==='in')return M(...vs);
    if(t.name==='=')return E(...vs);
    const d=ids.get(t.name);if(!d||vs.length!==d.arity)throw Error('bad name or arity '+t.name);
    return Rel(label(d.id),vs.reduceRight((q,v)=>cons(v,q),nil));
  }
  if(t.op==='all'||t.op==='ex'){
    if(env.has(t.v))throw Error('shadowed name '+t.v);
    const id=env.size,body=formula(t.p,new Map([...env,[t.v,id]]));
    return t.op==='all'?A(label(id),body):ex(label(id),body);
  }
  const left=formula(t.p,env);
  if(t.op==='not')return neg(left);
  const right=formula(t.q,env);
  if(t.op==='implies')return I(left,right);
  if(t.op==='and')return and(left,right);
  if(t.op==='iff')return and(I(left,right),I(right,left));
  throw Error('unknown op '+t.op);
}
const neededPredicates=new Set();
function collectPredicates(t){
  if(t.name){neededPredicates.add(t.name);return;}
  collectPredicates(t.p);
  if(t.q)collectPredicates(t.q);
}
if(chainChoice){
  collectPredicates(axiom);
  for(const d of defs.toReversed())if(neededPredicates.has(d.name))collectPredicates(d.body);
}
for(const d of defs){
  if(chainChoice&&!neededPredicates.has(d.name))continue;
  // Check the right side ahead of registering its own symbol, so dependencies are strictly earlier.
  formula(all(d.params.join(' '),d.body));
  ids.set(d.name,{id:ids.size,arity:d.params.length});
  if(sharedDefs){
    const env=new Map(d.params.map((param,i)=>[param,i]));
    add(d.name,mk('Def',formula(app(d.name,...d.params),env),formula(d.body,env)));
  }else{
    add(d.name,Th(formula(all(d.params.join(' '),iff(app(d.name,...d.params),d.body)))));
  }
}
add(mode==='rank'?'rank-plus-two-and-DC':'choice-and-proper-ultrapower-I0',Th(formula(axiom)));
if(treeNames){
  // Every substituted object is a finite tree, hence already an admissible name.
  spec.rules=spec.rules.filter(r=>r.head[0]!=='N'&&r.head[0]!=='D');
  for(const r of spec.rules)r.premises=r.premises.filter(p=>p[0]!=='N');
  add('leaf-fork',D(nil,cons('x','y')));
  add('fork-leaf',D(cons('x','y'),nil));
  add('distinct-left',D(cons('x','y'),cons('u','v')),D('x','u'));
  add('distinct-right',D(cons('x','y'),cons('u','v')),D('y','v'));
}
const vm=makeRomProgram(spec,true,compact),order=frequencyOrder(vm);
const blocks=Array.from({length:vm.stacks},()=>[]);let j=-1;
for(const symbol of vm.initial){if(symbol===1)j++;else blocks[j].push(symbol);}
const initial=[];for(const i of order){initial.push(1);for(const s of blocks[i])initial.push(s);}initial.push(1);
const index=new Map(order.map((s,i)=>[s,i]));
const reordered={...vm,initial,order,program:vm.program.map(r=>[r[0],index.get(r[1]),...r.slice(2)])};
if(compact){
  const {emitCompact}=await import('./compact.mjs');
  emitCompact(topLevels?'rank-level':upper?'rank-upper':marked?'rank-marked':chainChoice?'rank-chain':treeNames?mode+'-tree':sharedDefs?mode+'-shared':mode,vm,reordered,spec,blockLoader);
  process.exit(0);
}
const wide=wideMachine(reordered),binary=binaryMachine(wide,true),core=compress(binary.table);
const checks={logical:checkLogical(reordered,wide),binary:checkBinary(wide,binary),quotient:checkQuotient(binary.table,core)};
checks.ruleImage=auditImage(spec,vm);
const candidates=[];
for(const width of [12,16,20,24,28,32]){const table=blockLoader(core.table,initial,width); candidates.push({width,states:table.table.length/2});}
candidates.sort((a,b)=>a.states-b.states);const winner=blockLoader(core.table,initial,candidates[0].width);
const n=winner.table.length/2;
checks.loader=checkLoader(winner,reordered);
const bytes=Buffer.from(Array.from(winner.table,(d,i)=>[i>>1,i%2,d%2,(d&2)?'R':'L',d>>>2].join(' ')).join('\n')+'\n');
if(bytes.toString('ascii').trimEnd().split('\n').length!==2*n)throw Error('invalid table');
const sha256=createHash('sha256').update(bytes).digest('hex');
const report={states:n,rows:2*n,sha256,core:core.table.length/2,loader:winner.offset,loaderWidth:winner.width,loaderSteps:winner.steps,definitions:defs.length,rules:spec.rules.length,romBits:vm.romBits.length,checks,candidates};
fs.writeFileSync(new URL(mode==='rank'?'rank2.tm':'direct-i0.tm',import.meta.url),bytes);fs.writeFileSync(new URL(mode==='rank'?'receipt.json':'direct-receipt.json',import.meta.url),JSON.stringify(report,null,2)+'\n');
console.log(report);

